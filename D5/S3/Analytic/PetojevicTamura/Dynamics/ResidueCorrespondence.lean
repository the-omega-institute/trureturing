/- GID: D5/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence
   generality: G
   mirror-B: D5/B/S3/Analytic/PetojevicTamura/Dynamics/ResidueCorrespondence
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Residue Correspondence. -/

module

public import D5.S3.Analytic.PetojevicTamura.Dynamics.CollatzInvariant
public import D5.S3.Analytic.PetojevicTamura.Dynamics.UniformCoalescence
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.LinearCombination

@[expose] public section

/-!
# Dyadic cylinders and balanced shortcut coalescence

The discrete correspondence in Leen's canonical pair kernel (doi:10.5281/zenodo.23268751,
§2.1) and Petojević–Tamura's exceptional fractions (arXiv:2611.39424v1, §12.1).
-/

namespace PetojevicTamura.ResidueCorrespondence

open UniformCoalescence
open scoped BigOperators

def parity (x : ℤ) : Bool := decide (x % 2 = 1)

def swap (s : PairState) (b : Bool) : Bool :=
  decide (s.level = 0 ∧ s.offset % 2 ≠ 0) && b

/-- The next base, written in terms of the quotient of the current base by two. -/
def nextBase (s : PairState) (b : Bool) (x : ℤ) : ℤ :=
  if b then
    if swap s b then x / 2 + (s.offset + 1) / 2 else 3 * (x / 2) + 2
  else x / 2

def labels : (n : ℕ) → PairState → ℤ → Fin n → Bool
  | 0, _, _ => Fin.elim0
  | n + 1, s, x =>
    let b := parity x
    Fin.cons b (labels n (step s b) (nextBase s b x))

def endpoint : (n : ℕ) → PairState → ℤ → PairState
  | 0, s, _ => s
  | n + 1, s, x =>
    let b := parity x
    endpoint n (step s b) (nextBase s b x)

private theorem parity_eq_iff (x y : ℤ) : parity x = parity y ↔ x % 2 = y % 2 := by
  unfold parity
  simp only [decide_eq_decide]
  omega

private theorem cancel_three (n : ℕ) (u v : ℤ) :
    3 * u ≡ 3 * v [ZMOD (2 : ℤ) ^ n] ↔ u ≡ v [ZMOD (2 : ℤ) ^ n] := by
  constructor
  · intro h
    obtain ⟨w, hw⟩ := Int.mod_coprime ((by decide : Nat.Coprime 3 2).pow_right n)
    push_cast at hw
    have hwu := hw.mul_right u
    have hwv := hw.mul_right v
    have h' := h.mul_left w
    rw [show w * (3 * u) = (3 * w) * u by ring,
      show w * (3 * v) = (3 * w) * v by ring] at h'
    simpa using hwu.symm.trans (h'.trans hwv)
  · exact Int.ModEq.mul_left 3

private theorem nextBase_modEq (n : ℕ) (s : PairState) (b : Bool) (x y : ℤ)
    (h : x % 2 = y % 2) :
    nextBase s b x ≡ nextBase s b y [ZMOD (2 : ℤ) ^ n] ↔
      x ≡ y [ZMOD (2 : ℤ) ^ (n + 1)] := by
  have hquot :
      x / 2 ≡ y / 2 [ZMOD (2 : ℤ) ^ n] ↔ x ≡ y [ZMOD (2 : ℤ) ^ (n + 1)] := by
    have hx : x = 2 * (x / 2) + x % 2 := by omega
    have hy : y = 2 * (y / 2) + x % 2 := by omega
    calc
      _ ↔ 2 * (x / 2) ≡ 2 * (y / 2) [ZMOD 2 * (2 : ℤ) ^ n] :=
        (Int.ModEq.mul_left_cancel_iff' (by decide : (2 : ℤ) ≠ 0)).symm
      _ ↔ 2 * (x / 2) + x % 2 ≡ 2 * (y / 2) + x % 2 [ZMOD 2 * (2 : ℤ) ^ n] :=
        ⟨Int.ModEq.add_right _, Int.ModEq.add_right_cancel' _⟩
      _ ↔ _ := by
        rw [← hx, ← hy, pow_succ, mul_comm]
  unfold nextBase
  split
  · split
    · exact ⟨fun h' => hquot.mp (h'.add_right_cancel' _),
        fun h' => (hquot.mpr h').add_right _⟩
    · exact ⟨fun h' => hquot.mp ((cancel_three n _ _).mp (h'.add_right_cancel' _)),
        fun h' => ((cancel_three n _ _).mpr (hquot.mpr h')).add_right _⟩
  · exact hquot

/-- Two starts from the same affine state have identical oriented labels exactly when
their starting bases represent the same residue modulo two to the path length. -/
theorem labels_eq_iff (n : ℕ) (s : PairState) (x y : ℤ) :
    labels n s x = labels n s y ↔ x ≡ y [ZMOD (2 : ℤ) ^ n] := by
  induction n generalizing s x y with
  | zero =>
    simp [Int.ModEq, Subsingleton.elim (labels 0 s x) (labels 0 s y)]
  | succ n ih =>
    constructor
    · intro h
      have hb : parity x = parity y := by
        simpa [labels] using congrFun h (0 : Fin (n + 1))
      have ht := congrArg Fin.tail h
      simp only [labels, Fin.tail_cons, ← hb] at ht
      exact (nextBase_modEq n s _ _ _ ((parity_eq_iff x y).mp hb)).mp ((ih _ _ _).mp ht)
    · intro h
      have htwo : (2 : ℤ) ∣ 2 ^ (n + 1) := by rw [pow_succ]; exact dvd_mul_left 2 _
      have hr : x % 2 = y % 2 := h.of_dvd htwo
      have hb := (parity_eq_iff x y).mpr hr
      have ht := (ih (step s (parity x)) _ _).mpr ((nextBase_modEq n s (parity x) x y hr).mpr h)
      simp only [labels, ← hb, ht]

def residueLabels (n : ℕ) (s : PairState) (r : Fin (2 ^ n)) : Fin n → Bool :=
  labels n s r.val

private theorem residueLabels_injective (n : ℕ) (s : PairState) :
    Function.Injective (residueLabels n s) := by
  intro r t h
  have hmod := (labels_eq_iff n s (r.val : ℤ) (t.val : ℤ)).mp h
  have hr : (r.val : ℤ) < (2 : ℤ) ^ n := by exact_mod_cast r.isLt
  have ht : (t.val : ℤ) < (2 : ℤ) ^ n := by exact_mod_cast t.isLt
  have he := hmod.eq
  rw [Int.emod_eq_of_lt (by positivity) hr, Int.emod_eq_of_lt (by positivity) ht] at he
  exact Fin.ext (by exact_mod_cast he)

/-- Each oriented label word determines one residue, even after absorption. -/
noncomputable def residueEquiv (n : ℕ) (s : PairState) : Fin (2 ^ n) ≃ (Fin n → Bool) :=
  Equiv.ofBijective (residueLabels n s) <| by
    have hcard : Fintype.card (Fin (2 ^ n)) = Fintype.card (Fin n → Bool) := by
      simp
    exact (Fintype.bijective_iff_injective_and_card _).mpr ⟨residueLabels_injective n s, hcard⟩

private theorem pow_three_mod_two (k : ℕ) : (3 : ℤ) ^ k % 2 = 1 := by
  induction k with
  | zero => decide
  | succ k ih => rw [pow_succ, Int.mul_emod, ih]; decide

private theorem double_T (a : ℕ+) :
    2 * ((T a : ℕ) : ℤ) =
      if ((a : ℕ) : ℤ) % 2 = 1 then 3 * ((a : ℕ) : ℤ) + 1 else (a : ℕ) := by
  have h : 2 * (T a : ℕ) =
      if (a : ℕ) % 2 = 1 then 3 * (a : ℕ) + 1 else (a : ℕ) := by
    change 2 * (if (a : ℕ) % 2 = 0 then (a : ℕ) / 2 else (3 * (a : ℕ) + 1) / 2) = _
    by_cases hp : (a : ℕ) % 2 = 0
    · rw [ite_eq_left hp, ite_eq_right (by omega)]
      omega
    · rw [ite_eq_right hp, ite_eq_left (by omega)]
      omega
  by_cases hp : ((a : ℕ) : ℤ) % 2 = 1
  · rw [ite_eq_left hp]
    have ha : (a : ℕ) % 2 = 1 := by exact_mod_cast hp
    rw [ite_eq_left ha] at h
    exact_mod_cast h
  · rw [ite_eq_right hp]
    have ha : (a : ℕ) % 2 ≠ 1 := by exact_mod_cast hp
    rw [ite_eq_right ha] at h
    exact_mod_cast h

private theorem half_of_even (x : ℤ) (h : x % 2 = 0) : 2 * (x / 2) = x := by omega

private theorem nextBase_of_pair (s : PairState) (a b : ℕ+)
    (h : ((b : ℕ) : ℤ) = 3 ^ s.level * ((a : ℕ) : ℤ) + s.offset) :
    nextBase s (parity (a : ℕ)) (a : ℕ) =
      if swap s (parity (a : ℕ)) then ((T b : ℕ) : ℤ) else ((T a : ℕ) : ℤ) := by
  have ha := double_T a
  have hb := double_T b
  by_cases hp : ((a : ℕ) : ℤ) % 2 = 1
  · rw [ite_eq_left hp] at ha
    simp only [parity, hp, decide_true, nextBase, ite_true]
    split
    · rename_i hswap
      have hs : s.level = 0 ∧ s.offset % 2 ≠ 0 := by simpa [swap] using hswap
      rw [hs.1, pow_zero, one_mul] at h
      rw [ite_eq_right (by omega)] at hb
      omega
    · omega
  · rw [ite_eq_right hp] at ha
    simp only [parity, hp, decide_false, nextBase, Bool.false_eq_true, ite_false,
      swap, Bool.and_false]
    omega

/-- The affine level and offset, with the odd-step counts listed in the same orientation. -/
private def Coupled (s : PairState) (a b : ℕ+) (i j : ℕ) : Prop :=
  j = i + s.level ∧ ((b : ℕ) : ℤ) = 3 ^ s.level * ((a : ℕ) : ℤ) + s.offset

private theorem coupled_step (s : PairState) (a b : ℕ+) (i j : ℕ)
    (h : Coupled s a b i j) :
    let ε := parity (a : ℕ)
    let i' := i + (a : ℕ) % 2
    let j' := j + (b : ℕ) % 2
    if swap s ε then Coupled (step s ε) (T b) (T a) j' i'
    else Coupled (step s ε) (T a) (T b) i' j' := by
  obtain ⟨hlevel, hd⟩ := h
  rcases s with ⟨k, d⟩
  dsimp only at hlevel hd
  have ha := double_T a
  have hb := double_T b
  have hparity : ((b : ℕ) : ℤ) % 2 = (((a : ℕ) : ℤ) + d) % 2 := by
    rw [hd, Int.add_emod, Int.mul_emod, pow_three_mod_two, one_mul, Int.emod_emod]
    exact (Int.add_emod _ _ _).symm
  have hp := pow_three_mod_two k
  have castA : (((a : ℕ) : ℤ) % 2) = (((a : ℕ) % 2 : ℕ) : ℤ) := by norm_cast
  have castB : (((b : ℕ) : ℤ) % 2) = (((b : ℕ) % 2 : ℕ) : ℤ) := by norm_cast
  by_cases he : d % 2 = 0 <;> by_cases hx : ((a : ℕ) : ℤ) % 2 = 1
  · have hy : ((b : ℕ) : ℤ) % 2 = 1 := by omega
    rw [ite_eq_left hx] at ha
    rw [ite_eq_left hy] at hb
    have hhalf := half_of_even (3 * d + 1 - 3 ^ k) (by omega)
    simp [parity, swap, step, Coupled, he, hx]
    constructor
    · omega
    · apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
      linear_combination hb - (3 : ℤ) ^ k * ha + 3 * hd - hhalf
  · have hy : ((b : ℕ) : ℤ) % 2 ≠ 1 := by omega
    rw [ite_eq_right hx] at ha
    rw [ite_eq_right hy] at hb
    have hhalf := half_of_even d he
    simp [parity, swap, step, Coupled, he, hx]
    constructor
    · omega
    · apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
      linear_combination hb - (3 : ℤ) ^ k * ha + hd - hhalf
  · have hy : ((b : ℕ) : ℤ) % 2 ≠ 1 := by omega
    rw [ite_eq_left hx] at ha
    rw [ite_eq_right hy] at hb
    cases k with
    | zero =>
      rw [pow_zero, one_mul] at hd
      have hhalf := half_of_even (1 - 3 * d) (by omega)
      simp [parity, swap, step, Coupled, he, hx]
      constructor
      · omega
      · apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
        linear_combination ha - 3 * hb - 3 * hd - hhalf
    | succ k =>
      rw [pow_succ] at hd
      have hpk := pow_three_mod_two k
      have hhalf := half_of_even (d - 3 ^ k) (by omega)
      simp [parity, swap, step, Coupled, he, hx]
      constructor
      · omega
      · apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
        linear_combination hb - (3 : ℤ) ^ k * ha + hd - hhalf
  · have hy : ((b : ℕ) : ℤ) % 2 = 1 := by omega
    rw [ite_eq_right hx] at ha
    rw [ite_eq_left hy] at hb
    have hhalf := half_of_even (3 * d + 1) (by omega)
    simp only [parity, hx, decide_false, swap, Bool.and_false, Bool.false_eq_true,
      ite_false, step, he, Coupled, pow_succ]
    constructor
    · omega
    · apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
      linear_combination hb - ((3 : ℤ) ^ k * 3) * ha + 3 * hd - hhalf

private theorem oddCount_succ_start (n : ℕ) (a : ℕ+) :
    oddCount (n + 1) a = (a : ℕ) % 2 + oddCount n (T a) := by
  rw [oddCount, Finset.sum_range_succ']
  simp [oddCount, Function.iterate_succ_apply, add_comm]

private theorem coupled_absorbed_iff {s : PairState} {a b : ℕ+} {i j : ℕ}
    (h : Coupled s a b i j) : s = absorbed ↔ a = b ∧ i = j := by
  obtain ⟨hlevel, hd⟩ := h
  constructor
  · rintro rfl
    simp [absorbed] at hlevel hd
    exact ⟨hd.symm, hlevel.symm⟩
  · rintro ⟨rfl, rfl⟩
    have hk : s.level = 0 := by omega
    rw [hk, pow_zero, one_mul] at hd
    have hz : s.offset = 0 := by omega
    cases s
    simp_all [absorbed]

private theorem endpoint_coupled (n : ℕ) (s : PairState) (a b : ℕ+) (i j : ℕ)
    (h : Coupled s a b i j) :
    endpoint n s (a : ℕ) = absorbed ↔
      (T^[n]) a = (T^[n]) b ∧ i + oddCount n a = j + oddCount n b := by
  induction n generalizing s a b i j with
  | zero =>
    simpa [endpoint, oddCount] using coupled_absorbed_iff h
  | succ n ih =>
    have hs := coupled_step s a b i j h
    have hb := nextBase_of_pair s a b h.2
    simp only [endpoint, hb, Function.iterate_succ_apply, oddCount_succ_start]
    by_cases hswap : swap s (parity (a : ℕ)) = true
    · simp only [hswap, ite_true] at hs ⊢
      rw [ih _ _ _ _ _ hs]
      simp only [Nat.add_assoc]
      exact and_congr eq_comm eq_comm
    · simp only [hswap, Bool.false_eq_true, ite_false] at hs ⊢
      rw [ih _ _ _ _ _ hs]
      simp only [Nat.add_assoc]

/-- Absorption on the oriented path detects both equal endpoints and equal counts. -/
theorem endpoint_absorbed_iff_balanced (n : ℕ) (d : ℤ) (a b : ℕ+)
    (h : ((b : ℕ) : ℤ) = (a : ℕ) + d) :
    endpoint n ⟨0, d⟩ (a : ℕ) = absorbed ↔ Balanced n a b := by
  have hc : Coupled ⟨0, d⟩ a b 0 0 := by simpa [Coupled] using h
  simpa [Balanced] using endpoint_coupled n ⟨0, d⟩ a b 0 0 hc

/-- Evaluation of a path consisting of the indicated canonical transitions. -/
def follow : (n : ℕ) → PairState → (Fin n → Bool) → PairState
  | 0, s, _ => s
  | n + 1, s, w => follow n (step s (w 0)) (Fin.tail w)

private theorem endpoint_eq_follow (n : ℕ) (s : PairState) (x : ℤ) :
    endpoint n s x = follow n s (labels n s x) := by
  induction n generalizing s x with
  | zero => rfl
  | succ n ih =>
    simpa only [endpoint, labels, follow, Fin.cons_zero, Fin.tail_cons] using
      ih (step s (parity x)) (nextBase s (parity x) x)

private theorem mean_eq_word_average (f : PairState → ℝ) (n : ℕ) (s : PairState) :
    mean f n s = (∑ w : Fin n → Bool, f (follow n s w)) / (2 : ℝ) ^ n := by
  induction n generalizing s with
  | zero => simp [mean, follow]
  | succ n ih =>
    have he := (Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (n + 1) => Bool))
      (fun w => f (follow (n + 1) s w))).symm
    rw [he, Fintype.sum_prod_type, mean, ih, ih, pow_succ]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, follow, Fin.cons_zero, Fin.tail_cons]
    rw [Fintype.univ_bool]
    simp
    rw [add_div, div_div]
    ring

/-- Normalized counting of canonical leaves agrees with the sibling kernel mean. -/
private theorem mean_eq_residue_average (f : PairState → ℝ) (n : ℕ) (s : PairState) :
    mean f n s = (∑ r : Fin (2 ^ n), f (endpoint n s r.val)) / (2 : ℝ) ^ n := by
  rw [mean_eq_word_average]
  congr 1
  simpa only [residueEquiv, Equiv.ofBijective_apply, residueLabels, ← endpoint_eq_follow] using
    (Equiv.sum_comp (residueEquiv n s) (fun w => f (follow n s w))).symm

/-- The canonical representative of an arbitrary integer class, including zero. -/
def residueOf (n : ℕ) (x : ℤ) : Fin (2 ^ n) :=
  ⟨(x % (2 : ℤ) ^ n).toNat, by
    have hnonneg := Int.emod_nonneg x (show (2 : ℤ) ^ n ≠ 0 by positivity)
    have hb := Int.emod_lt_of_pos x (show 0 < (2 : ℤ) ^ n by positivity)
    have hh : ((x % (2 : ℤ) ^ n).toNat : ℤ) < ((2 ^ n : ℕ) : ℤ) := by
      rw [Int.toNat_of_nonneg hnonneg]
      exact_mod_cast hb
    exact_mod_cast hh⟩

private theorem residueOf_modEq (n : ℕ) (x : ℤ) :
    ((residueOf n x).val : ℤ) ≡ x [ZMOD (2 : ℤ) ^ n] := by
  change ((x % (2 : ℤ) ^ n).toNat : ℤ) ≡ x [ZMOD (2 : ℤ) ^ n]
  rw [Int.toNat_of_nonneg (Int.emod_nonneg x (by positivity))]
  exact Int.mod_modEq _ _

/-- The exceptional classes in a complete period modulo `2^n` for the signed shift `d`. -/
def exceptionalResidues (n : ℕ) (d : ℤ) : Finset (Fin (2 ^ n)) :=
  Finset.univ.filter fun r => endpoint n ⟨0, d⟩ r.val ≠ absorbed

/-- On every positive pair with shift `d`, the residue decides failure of balanced
coalescence by shortcut time `n`. The shift itself may be negative. -/
theorem mem_exceptionalResidues_iff (n : ℕ) (d : ℤ) (a b : ℕ+)
    (h : ((b : ℕ) : ℤ) = (a : ℕ) + d) :
    residueOf n (a : ℕ) ∈ exceptionalResidues n d ↔ ¬ Balanced n a b := by
  have hlabels := (labels_eq_iff n ⟨0, d⟩ _ _).mpr (residueOf_modEq n (a : ℕ))
  have he : endpoint n ⟨0, d⟩ (residueOf n (a : ℕ)).val = endpoint n ⟨0, d⟩ (a : ℕ) := by
    rw [endpoint_eq_follow, endpoint_eq_follow, hlabels]
  simpa only [exceptionalResidues, Finset.mem_filter, Finset.mem_univ, true_and, he] using
    not_congr (endpoint_absorbed_iff_balanced n d a b h)

/-- Leen's surviving path mass is exactly the exceptional fraction of one dyadic period. -/
theorem exceptional_fraction_eq_survival (n : ℕ) (d : ℤ) :
    ((exceptionalResidues n d).card : ℝ) / (2 : ℝ) ^ n = survival n ⟨0, d⟩ := by
  rw [survival, mean_eq_residue_average]
  congr 1
  rw [exceptionalResidues, Finset.natCast_card_filter]
  apply Finset.sum_congr rfl
  intro r _
  by_cases h : endpoint n ⟨0, d⟩ (r.val : ℤ) = absorbed <;> simp [h]

/-- Conditional uniform exceptional fractions for all shifts in the same window. -/
theorem uniform_exceptional_fraction_of_state_tail
    (C : ℝ) (hC : 0 ≤ C)
    (tail : ∀ (s : PairState) (t : ℕ), 1 ≤ t →
      survival t s ≤ C * ((s.level : ℝ) + 1 + offsetMoment s) / Real.sqrt t)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ (H : ℕ) (d : ℤ), d.natAbs ≤ H →
      let n := burnLength H + M * (burnLength H + 1)
      ((exceptionalResidues n d).card : ℝ) / (2 : ℝ) ^ n ≤ ε := by
  obtain ⟨M, hM, h⟩ := uniform_depth_of_state_tail C hC tail ε hε
  exact ⟨M, hM, fun H d hd => (exceptional_fraction_eq_survival _ _).le.trans (h H d hd)⟩

end PetojevicTamura.ResidueCorrespondence
