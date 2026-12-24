/- GID: D5/S3/Analytic/Fourier/CauchyPositiveRayChannelGrading
   generality: G
   mirror-B: D5/B/S3/Analytic/Fourier/CauchyPositiveRayChannelGrading
   mirror-E: none(waiver:symbolic-proof-no-numeric-artifact)
   anchors: []
   utility: none
   digest: Sharp weighted slot bounds for the three positive-ray Cauchy channel families. -/

import Mathlib.Algebra.Order.Rearrangement
import Mathlib.Algebra.Order.SuccPred
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fin.Rev
import Mathlib.Order.SuccPred.Int
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! # Finite positive-ray Cauchy channel grading

The constructors encode the two right endpoint families and the left sliver family of
Books #10454, Sections 3–4. The two natural indices are the denominator level and the
orthogonal polynomial degree. The cost counts the full aperture exponent per offset.
-/

set_option autoImplicit false

namespace D5.S3.Analytic.Fourier.CauchyPositiveRayChannelGrading

open Finset

/-- The dyad label includes the endpoint, the denominator level, and the polynomial degree. -/
inductive Channel
  | lower (level degree : ℕ)
  | upper (level degree : ℕ)
  | outer (level degree : ℕ)
  deriving DecidableEq

/-- The offset-independent aperture degree. -/
def base : Channel → ℕ
  | .lower m h | .upper m h => 2 * m + 4 * h
  | .outer m h => 2 * m + 2 * h

/-- The full aperture degree per row or column offset. -/
def slope : Channel → ℕ
  | .lower m _ | .upper m _ => 2 * m + 1
  | .outer m _ => 2 * m + 2

/-- The number of channels with slope at least three. -/
def highCount {n : ℕ} (channels : Fin n → Channel) : ℕ :=
  (univ.filter fun i => 3 ≤ slope (channels i)).card

/-- The number of channels with slope two. -/
def twoCount {n : ℕ} (channels : Fin n → Channel) : ℕ :=
  (univ.filter fun i => slope (channels i) = 2).card

/-- The cost of a term with independently assigned row and column offsets. -/
def assignmentCost {n : ℕ} (channels : Fin n → Channel)
    (rows cols : Fin n → ℕ) (rowPerm colPerm : Equiv.Perm (Fin n)) : ℕ :=
  (∑ i, base (channels i)) +
    (∑ i, rows i * slope (channels (rowPerm i))) +
    ∑ i, cols i * slope (channels (colPerm i))

/-- The weighted lower bound of equation (13). Its domain is `p + s ≤ n`. -/
def countBound (n p s : ℕ) : ℕ :=
  let d := n - p - s
  2 * p + 3 * p * (p - 1) + s * (s - 1) + 2 * s * (2 * p + s - 1) +
    4 * (∑ h ∈ range d, h / 2) + d * (n + p + s - 1)

/-- The extra charge forced by a pair of noninitial offset lists. -/
def offsetExcess {n : ℕ} (rows cols : Fin n → ℕ) : ℕ :=
  ∑ i, (rows i - i.val + (cols i - i.val))

private def degreeCode : Channel → ℕ
  | .lower _ h => 2 * h
  | .upper _ h => 2 * h + 1
  | .outer _ h => h

private theorem slope_pos (c : Channel) : 1 ≤ slope c := by
  cases c <;> simp [slope]

private theorem base_high (c : Channel) (h : 3 ≤ slope c) : 2 ≤ base c := by
  cases c <;> simp only [slope, base] at * <;> omega

private theorem base_two (c : Channel) (h : slope c = 2) : base c = 2 * degreeCode c := by
  cases c <;> simp only [slope, base, degreeCode] at * <;> omega

private theorem base_one (c : Channel) (h : slope c = 1) :
    base c = 4 * (degreeCode c / 2) := by
  cases c <;> simp only [slope, base, degreeCode] at * <;> omega

private theorem code_injective_on {q : ℕ} (hq : q = 1 ∨ q = 2) {a b : Channel}
    (ha : slope a = q) (hb : slope b = q) (hab : degreeCode a = degreeCode b) : a = b := by
  rcases hq with rfl | rfl <;> cases a <;> cases b <;>
    simp only [slope, degreeCode, Channel.lower.injEq, Channel.upper.injEq,
      Channel.outer.injEq] at * <;> try omega

private theorem initial_le {n : ℕ} {a : Fin n → ℕ} (ha : StrictMono a) (i : Fin n) :
    i.val ≤ a i := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => exact Nat.zero_le _
    | succ i ih =>
      have h := ha (Fin.castSucc_lt_succ (i := i))
      exact Nat.succ_le_of_lt (lt_of_le_of_lt ih h)

private theorem prefix_le {n : ℕ} {a : Fin n → ℕ} (ha : Function.Injective a)
    (f : ℕ → ℕ) (hf : Monotone f) :
    (∑ i : Fin n, f i.val) ≤ ∑ i, f (a i) := by
  let σ := Tuple.sort a
  have hs : StrictMono (a ∘ σ) :=
    (Tuple.monotone_sort a).strictMono_of_injective (ha.comp σ.injective)
  calc
    _ ≤ ∑ i, f (a (σ i)) := sum_le_sum fun i _ => hf (initial_le hs i)
    _ = _ := Equiv.sum_comp σ (f ∘ a)

private theorem sum_twice_offset (n a : ℕ) :
    (∑ i : Fin n, 2 * (a + i.val)) = n * (2 * a + n - 1) := by
  calc
    _ = 2 * a * n + (∑ i : Fin n, i.val) * 2 := by
      simp only [Nat.mul_add, sum_add_distrib, sum_const, card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← mul_sum]
      change n * (2 * a) + 2 * _ = 2 * a * n + _ * 2
      ring
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => i), Finset.sum_range_id_mul_two]
      cases n with
      | zero => simp
      | succ n =>
        rw [show n + 1 - 1 = n by omega, show 2 * a + (n + 1) - 1 = 2 * a + n by omega]
        ring

private theorem countBound_split {p s d : ℕ} :
    countBound (p + s + d) p s =
      (2 * p + 3 * p * (p - 1)) +
      (s * (s - 1) + 2 * s * (2 * p + s - 1)) +
      (4 * (∑ i : Fin d, i.val / 2) + d * (2 * (p + s) + d - 1)) := by
  simp only [countBound, show p + s + d - p - s = d by omega,
    Fin.sum_univ_eq_sum_range (fun i : ℕ => i / 2)]
  rw [show p + s + d + p + s = 2 * (p + s) + d by omega]
  ac_rfl

private theorem block_bound {p s d : ℕ} (channels : Fin (p + s + d) → Channel)
    (hinj : Function.Injective channels)
    (hhigh : ∀ i : Fin p, 3 ≤ slope (channels ((i.castAdd s).castAdd d)))
    (htwo : ∀ i : Fin s, slope (channels ((i.natAdd p).castAdd d)) = 2)
    (hone : ∀ i : Fin d, slope (channels (i.natAdd (p + s))) = 1) :
    countBound (p + s + d) p s ≤ ∑ i, (base (channels i) + 2 * i.val * slope (channels i)) := by
  rw [countBound_split, Fin.sum_univ_add, Fin.sum_univ_add]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · calc
      _ = ∑ i : Fin p, (2 + 3 * (2 * i.val)) := by
        rw [sum_add_distrib, ← mul_sum]
        have h := sum_twice_offset p 0
        simp only [Nat.zero_add, Nat.mul_zero] at h
        rw [h]
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        change 2 * p + 3 * p * (p - 1) = p * 2 + 3 * (p * (p - 1))
        ring
      _ ≤ _ := sum_le_sum fun i _ =>
        Nat.add_le_add (base_high _ (hhigh i)) (by
          simpa [Nat.mul_comm] using Nat.mul_le_mul_left (2 * i.val) (hhigh i))
  · let mid := fun i : Fin s => channels ((i.natAdd p).castAdd d)
    have hc : Function.Injective (degreeCode ∘ mid) := by
      intro i j hij
      have hh := hinj (code_injective_on (Or.inr rfl) (htwo i) (htwo j) hij)
      exact Fin.ext (by simpa using congrArg Fin.val hh)
    simp only [sum_add_distrib]
    refine Nat.add_le_add ?_ ?_
    · calc
        _ = ∑ i : Fin s, 2 * i.val := by simpa using (sum_twice_offset s 0).symm
        _ ≤ ∑ i, 2 * degreeCode (mid i) :=
          prefix_le hc _ (fun _ _ h => Nat.mul_le_mul_left 2 h)
        _ = _ := sum_congr rfl fun i _ => (base_two _ (htwo i)).symm
    · calc
        _ = 2 * (∑ i : Fin s, 2 * (p + i.val)) := by
          rw [sum_twice_offset, Nat.mul_assoc]
        _ ≤ _ := by
          apply le_of_eq
          rw [mul_sum]
          exact sum_congr rfl fun i _ => by simp [htwo i, Nat.mul_comm]
  · let last := fun i : Fin d => channels (i.natAdd (p + s))
    have hc : Function.Injective (degreeCode ∘ last) := by
      intro i j hij
      have hh := hinj (code_injective_on (Or.inl rfl) (hone i) (hone j) hij)
      exact Fin.ext (by simpa using congrArg Fin.val hh)
    simp only [sum_add_distrib]
    refine Nat.add_le_add ?_ ?_
    · rw [mul_sum]
      calc
        _ ≤ ∑ i, 4 * (degreeCode (last i) / 2) :=
          prefix_le hc _ (fun _ _ h => Nat.mul_le_mul_left 4 (Nat.div_le_div_right h))
        _ = _ := sum_congr rfl fun i _ => (base_one _ (hone i)).symm
    · rw [← sum_twice_offset]
      apply le_of_eq
      exact sum_congr rfl fun i _ => by simp [hone i]

private theorem count_cut {n : ℕ} (channels : Fin n → Channel) :
    highCount channels + twoCount channels =
      (univ.filter fun i => 2 ≤ slope (channels i)).card := by
  rw [highCount, twoCount, ← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_union, mem_filter, mem_univ, true_and]
    omega
  · apply disjoint_left.mpr
    intro i
    simp only [mem_filter, mem_univ, true_and]
    omega

private theorem two_cuts_le {n : ℕ} (channels : Fin n → Channel) :
    highCount channels + twoCount channels ≤ n := by
  rw [count_cut]
  simpa using (card_filter_le (s := univ) (p := fun i => 2 ≤ slope (channels i)))

private theorem sorted_bound {n : ℕ} (channels : Fin n → Channel)
    (hinj : Function.Injective channels) (hanti : Antitone (slope ∘ channels)) :
    countBound n (highCount channels) (twoCount channels) ≤
      ∑ i, (base (channels i) + 2 * i.val * slope (channels i)) := by
  let p := highCount channels
  let s := twoCount channels
  let d := n - (p + s)
  have hn : p + s + d = n := Nat.add_sub_of_le (two_cuts_le channels)
  let cast := Fin.castOrderIso hn
  let split := channels ∘ cast
  have h3 (i : Fin n) : i.val < p ↔ 3 ≤ slope (channels i) :=
    Tuple.lt_card_ge_iff_apply_ge_of_antitone (j := i) (a := 3) hanti
  have h2 (i : Fin n) : i.val < p + s ↔ 2 ≤ slope (channels i) := by
    simpa only [p, s, count_cut, Function.comp_apply] using
      (Tuple.lt_card_ge_iff_apply_ge_of_antitone (j := i) (a := 2) hanti)
  have h := block_bound split (hinj.comp cast.injective)
    (fun i => (h3 _).mp i.isLt)
    (fun i => by
      have ha := (h2 (cast ((i.natAdd p).castAdd d))).mp (by
        change p + i.val < p + s
        omega)
      have hb : ¬ 3 ≤ slope (split ((i.natAdd p).castAdd d)) := by
        intro hab
        have := (h3 _).mpr hab
        change p + i.val < p at this
        omega
      change 2 ≤ slope (split ((i.natAdd p).castAdd d)) at ha
      omega)
    (fun i => by
      have hb : ¬ 2 ≤ slope (split (i.natAdd (p + s))) := by
        intro hab
        have := (h2 _).mpr hab
        change p + s + i.val < p + s at this
        omega
      have := slope_pos (split (i.natAdd (p + s)))
      omega)
  calc
    _ = countBound (p + s + d) p s := congrArg (fun k => countBound k p s) hn.symm
    _ ≤ _ := h
    _ = _ := Equiv.sum_comp cast.toEquiv
      (fun i => base (channels i) + 2 * i.val * slope (channels i))

private theorem sorted_assignment {n : ℕ} (channels : Fin n → Channel) :
    ∃ σ : Equiv.Perm (Fin n), Antitone (fun i => slope (channels (σ i))) := by
  let q := slope ∘ channels
  refine ⟨Fin.revPerm.trans (Tuple.sort q), ?_⟩
  intro i j hij
  exact Tuple.monotone_sort q (Fin.rev_le_rev.mpr hij)

private theorem offset_comparison {n : ℕ} {q : Fin n → ℕ}
    (hq : ∀ i, 1 ≤ q i) (offsets : Fin n → ℕ) (ho : StrictMono offsets) :
    (∑ i, i.val * q i) + (∑ i, (offsets i - i.val)) ≤ ∑ i, offsets i * q i := by
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  calc
    _ ≤ i.val * q i + (offsets i - i.val) * q i := by
      apply Nat.add_le_add_left
      simpa using Nat.mul_le_mul_left (offsets i - i.val) (hq i)
    _ = _ := by rw [← add_mul, Nat.add_comm i.val, Nat.sub_add_cancel (initial_le ho i)]

private theorem sorted_cost_comparison {n : ℕ} (channels : Fin n → Channel)
    (rows cols : Fin n → ℕ) (hr : StrictMono rows) (hc : StrictMono cols)
    (σ : Equiv.Perm (Fin n)) :
    assignmentCost channels Fin.val Fin.val σ σ + offsetExcess rows cols ≤
      assignmentCost channels rows cols σ σ := by
  let q := fun i => slope (channels (σ i))
  have hq (i : Fin n) : 1 ≤ q i := slope_pos _
  have hrow := offset_comparison hq rows hr
  have hcol := offset_comparison hq cols hc
  unfold assignmentCost offsetExcess
  rw [sum_add_distrib]
  change (∑ i, base (channels i)) + (∑ i, i.val * q i) + (∑ i, i.val * q i) +
    ((∑ i, (rows i - i.val)) + ∑ i, (cols i - i.val)) ≤
    (∑ i, base (channels i)) + (∑ i, rows i * q i) + ∑ i, cols i * q i
  omega

private theorem slope_order_is_optimal {n : ℕ} (channels : Fin n → Channel)
    (offsets : Fin n → ℕ) (ho : StrictMono offsets) (σ τ : Equiv.Perm (Fin n))
    (hs : Antitone (fun i => slope (channels (σ i)))) :
    (∑ i, offsets i * slope (channels (σ i))) ≤ (∑ i, offsets i * slope (channels (τ i))) ∧
    ((∑ i, offsets i * slope (channels (σ i))) = (∑ i, offsets i * slope (channels (τ i))) ↔
      Antitone (fun i => slope (channels (τ i)))) := by
  let q := slope ∘ channels
  let weight := q ∘ σ
  let reassign := τ.trans σ.symm
  have ha : Antivary offsets weight := ho.monotone.antivary hs
  have he : weight ∘ reassign = q ∘ τ := by ext i; simp [weight, reassign]
  have hmono : Antivary offsets (q ∘ τ) ↔ Antitone (q ∘ τ) := by
    refine ⟨?_, fun h => ho.monotone.antivary h⟩
    intro h i j hij
    rcases lt_or_eq_of_le hij with hij | rfl
    · exact le_of_not_gt fun hlt => (not_le_of_gt (ho hij)) (h hlt)
    · exact le_rfl
  have hle := ha.sum_mul_le_sum_mul_comp_perm (σ := reassign)
  have heq := ha.sum_mul_eq_sum_mul_comp_perm_iff (σ := reassign)
  change (∑ i, offsets i * weight i) ≤ (∑ i, offsets i * (weight ∘ reassign) i) at hle
  change ((∑ i, offsets i * (weight ∘ reassign) i) = (∑ i, offsets i * weight i) ↔
    Antivary offsets (weight ∘ reassign)) at heq
  rw [he] at hle heq
  exact ⟨hle, eq_comm.trans (heq.trans hmono)⟩

/-- Equations (12) and (13) for arbitrary distinct dyads and strictly increasing offsets.
A decreasing slope assignment minimizes both side costs. Equality with that assignment
holds precisely when each side also has decreasing slopes, allowing arbitrary ties. -/
theorem weighted_assignment_bound {n : ℕ} (channels : Fin n → Channel)
    (rows cols : Fin n → ℕ) (hinj : Function.Injective channels)
    (hr : StrictMono rows) (hc : StrictMono cols) (σ rowPerm colPerm : Equiv.Perm (Fin n))
    (hs : Antitone (fun i => slope (channels (σ i)))) :
    countBound n (highCount channels) (twoCount channels) ≤
      assignmentCost channels Fin.val Fin.val σ σ ∧
    assignmentCost channels Fin.val Fin.val σ σ + offsetExcess rows cols ≤
      assignmentCost channels rows cols σ σ ∧
    assignmentCost channels rows cols σ σ ≤ assignmentCost channels rows cols rowPerm colPerm ∧
    (assignmentCost channels rows cols σ σ = assignmentCost channels rows cols rowPerm colPerm ↔
      Antitone (fun i => slope (channels (rowPerm i))) ∧
      Antitone (fun i => slope (channels (colPerm i)))) := by
  let sorted := channels ∘ σ
  have hcount (P : Channel → Prop) [DecidablePred P] :
      (univ.filter fun i => P (sorted i)).card = (univ.filter fun i => P (channels i)).card := by
    calc
      _ = ∑ i, if P (sorted i) then 1 else 0 :=
        (sum_boole (R := ℕ) (fun i => P (sorted i)) univ).symm
      _ = ∑ i, if P (channels i) then 1 else 0 :=
        Equiv.sum_comp σ fun i => if P (channels i) then 1 else 0
      _ = _ := sum_boole (R := ℕ) _ _
  have h := sorted_bound sorted (hinj.comp σ.injective) hs
  have hb : (∑ i, base (sorted i)) = ∑ i, base (channels i) :=
    Equiv.sum_comp σ (base ∘ channels)
  have hrow := slope_order_is_optimal channels rows hr σ rowPerm hs
  have hcol := slope_order_is_optimal channels cols hc σ colPerm hs
  refine ⟨?_, sorted_cost_comparison channels rows cols hr hc σ, ?_, ?_⟩
  · have hhigh : highCount sorted = highCount channels := hcount (fun c => 3 ≤ slope c)
    have htwo : twoCount sorted = twoCount channels := hcount (fun c => slope c = 2)
    rw [hhigh, htwo, sum_add_distrib, hb] at h
    rw [assignmentCost]
    simpa only [two_mul, Nat.add_mul, sum_add_distrib, Nat.add_assoc, sorted,
      Function.comp_apply] using h
  · exact Nat.add_le_add (Nat.add_le_add_left hrow.1 _) hcol.1
  · unfold assignmentCost
    constructor
    · intro he
      exact ⟨hrow.2.mp (by have := hrow.1; have := hcol.1; omega),
        hcol.2.mp (by have := hrow.1; have := hcol.1; omega)⟩
    · rintro ⟨h₁, h₂⟩
      rw [hrow.2.mpr h₁, hcol.2.mpr h₂]


/-- The five extremal aperture degrees, with index zero corresponding to exterior size six. -/
def exteriorMinimum (k : Fin 5) : ℕ := ![42, 60, 82, 106, 134] k

/-- The complete list of minimizing pairs of channel counts at each exterior size. -/
def minimizingCounts (k : Fin 5) (p s : ℕ) : Prop :=
  if k.val = 0 then (p = 0 ∧ s = 2) ∨ (p = 1 ∧ s = 1)
  else if k.val = 4 then (p = 1 ∧ s = 3) ∨ (p = 2 ∧ s = 2)
  else p = 1 ∧ s = 2

instance (k : Fin 5) (p s : ℕ) : Decidable (minimizingCounts k p s) := by
  unfold minimizingCounts
  split <;> infer_instance

private def attainingChannels (p s : ℕ) {n : ℕ} (i : Fin n) : Channel :=
  if i.val < p then
    if i.val = 0 then .lower 1 0 else .upper 1 0
  else if i.val < p + s then .outer 0 (i.val - p)
  else
    let h := i.val - (p + s)
    if h % 2 = 0 then .lower 0 (h / 2) else .upper 0 (h / 2)

-- The two consecutive half-floors give the quarter-square floor, including x = -1.
private def quarterSquare (x : ℤ) : ℤ := x ^ 2 / 4

private theorem quarterSquare_eq_mul (x : ℤ) :
    quarterSquare x = (x / 2) * ((x + 1) / 2) := by
  have hsplit : x = 2 * (x / 2) + x % 2 := by omega
  have he : x ^ 2 = 4 * ((x / 2) * ((x + 1) / 2)) + x % 2 := by
    rcases (show x % 2 = 0 ∨ x % 2 = 1 by omega) with he | he
    · have h : (x + 1) / 2 = x / 2 := by omega
      rw [h, he]
      conv_lhs => rw [show x = 2 * (x / 2) by omega]
      ring
    · have h : (x + 1) / 2 = x / 2 + 1 := by omega
      rw [h, he]
      conv_lhs => rw [show x = 2 * (x / 2) + 1 by omega]
      ring
  unfold quarterSquare
  omega

private theorem quarterSquare_step (x : ℤ) :
    quarterSquare (x + 1) - quarterSquare x = (x + 1) / 2 := by
  rw [quarterSquare_eq_mul (x + 1), quarterSquare_eq_mul x,
    show (x + 1 + 1) / 2 = x / 2 + 1 by omega]
  ring

private theorem sum_half_floors (d : ℕ) :
    (↑(∑ h ∈ range d, h / 2) : ℤ) = quarterSquare ((d : ℤ) - 1) := by
  induction d with
  | zero => norm_num [quarterSquare]
  | succ d ih =>
    rw [sum_range_succ, Nat.cast_add, ih, Nat.cast_succ,
      show ((d : ℤ) + 1 - 1) = d by omega, Int.natCast_ediv]
    have h := quarterSquare_step ((d : ℤ) - 1)
    rw [sub_add_cancel, sub_eq_iff_eq_add, add_comm] at h
    exact h.symm

private theorem cast_mul_pred (a b : ℕ) (h : b = 0 → a = 0) :
    (a : ℤ) * (↑(b - 1) : ℤ) = (a : ℤ) * ((b : ℤ) - 1) := by
  by_cases hb : b = 0
  · simp [h hb]
  · rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hb), Nat.cast_one]

private theorem countBound_integer {n p s : ℕ} (h : p + s ≤ n) :
    let r : ℤ := (p : ℤ) + s
    (countBound n p s : ℤ) =
      n * ((n : ℤ) - 1) + 2 * r * (r - 1) + 2 * p * ((p : ℤ) + 1 - r) +
        4 * quarterSquare ((n : ℤ) - r - 1) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  dsimp only
  rw [countBound_split, Fin.sum_univ_eq_sum_range (fun i : ℕ => i / 2),
    Nat.mul_assoc 3 p, Nat.mul_assoc 2 s]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [cast_mul_pred p p id, cast_mul_pred s s id,
    cast_mul_pred s (2 * p + s) (by omega), cast_mul_pred d (2 * (p + s) + d) (by omega),
    sum_half_floors]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
  rw [show (p : ℤ) + s + d - ((p : ℤ) + s) - 1 = d - 1 by ring]
  ring

-- The gap factors around the two integer midpoints, which are equal or consecutive.
private theorem count_quadratic (r p : ℤ) :
    0 ≤ p * (p + 1 - r) + quarterSquare (r - 1) ∧
    (p * (p + 1 - r) + quarterSquare (r - 1) = 0 ↔
      p = (r - 1) / 2 ∨ p = r / 2) := by
  have hsum : (r - 1) / 2 + r / 2 = r - 1 := by omega
  rw [quarterSquare_eq_mul, sub_add_cancel,
    show p * (p + 1 - r) + (r - 1) / 2 * (r / 2) =
        (p - (r - 1) / 2) * (p - r / 2) by
      calc
        _ = p * (p - ((r - 1) / 2 + r / 2)) + (r - 1) / 2 * (r / 2) := by
          rw [hsum]
          ring
        _ = _ := by ring]
  refine ⟨?_, by rw [mul_eq_zero, sub_eq_zero, sub_eq_zero]⟩
  by_cases h : p ≤ (r - 1) / 2
  · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  · exact mul_nonneg (by omega) (by omega)

private def optimizedCount (n r : ℤ) : ℤ :=
  n * (n - 1) + 2 * r * (r - 1) - 2 * quarterSquare (r - 1) +
    4 * quarterSquare (n - r - 1)

private def countDifference (n r : ℤ) : ℤ :=
  4 * r - 2 * (r / 2) - 4 * ((n - r - 1) / 2)

private theorem optimizedCount_step (n r : ℤ) :
    optimizedCount n (r + 1) - optimizedCount n r = countDifference n r := by
  have hleft := quarterSquare_step (r - 1)
  rw [sub_add_cancel] at hleft
  have hright := quarterSquare_step (n - (r + 1) - 1)
  rw [show n - (r + 1) - 1 + 1 = n - r - 1 by ring] at hright
  unfold optimizedCount countDifference
  rw [show r + 1 - 1 = r by ring]
  linear_combination -2 * hleft - 4 * hright

private theorem countDifference_strictMono (n : ℤ) : StrictMono (countDifference n) := by
  apply strictMono_int_of_lt_succ
  intro r
  unfold countDifference
  omega

private theorem optimizedCount_minimum {n t : ℤ}
    (hleft : countDifference n (t - 1) < 0) (hright : 0 < countDifference n t) (r : ℤ) :
    optimizedCount n t ≤ optimizedCount n r ∧ (optimizedCount n r = optimizedCount n t ↔ r = t) := by
  have hmono := countDifference_strictMono n
  have hdown : StrictAntiOn (optimizedCount n) (Set.Iic t) := by
    apply strictAntiOn_of_add_one_lt Set.ordConnected_Iic
    intro a _ _ ha
    have h := (hmono.monotone (show a ≤ t - 1 by have : a + 1 ≤ t := ha; omega)).trans_lt hleft
    have hs := optimizedCount_step n a
    omega
  have hup : StrictMonoOn (optimizedCount n) (Set.Ici t) := by
    apply strictMonoOn_of_lt_add_one Set.ordConnected_Ici
    intro a _ ha _
    have h := hright.trans_le (hmono.monotone (show t ≤ a from ha))
    have hs := optimizedCount_step n a
    omega
  have hstrict (hne : r ≠ t) : optimizedCount n t < optimizedCount n r :=
    (lt_or_gt_of_ne hne).elim
      (fun h => hdown (Set.mem_Iic.mpr h.le) (Set.mem_Iic.mpr le_rfl) h)
      (fun h => hup (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr h.le) h)
  refine ⟨?_, ⟨fun h => by by_contra hn; exact (hstrict hn).ne h.symm, by rintro rfl; rfl⟩⟩
  rcases eq_or_ne r t with rfl | hne
  · exact le_rfl
  · exact (hstrict hne).le

private theorem count_minimum (k : Fin 5) (p s : ℕ) (h : p + s ≤ k.val + 6) :
    exteriorMinimum k ≤ countBound (k.val + 6) p s ∧
    (countBound (k.val + 6) p s = exteriorMinimum k ↔ minimizingCounts k p s) := by
  let n : ℤ := (k.val : ℤ) + 6
  let t : ℤ := if k.val = 0 then 2 else if k.val = 4 then 4 else 3
  have hleft : countDifference n (t - 1) < 0 := by
    fin_cases k <;> norm_num [n, t, countDifference]
  have hright : 0 < countDifference n t := by
    fin_cases k <;> norm_num [n, t, countDifference]
  have hvalue : optimizedCount n t = exteriorMinimum k := by
    fin_cases k <;> norm_num [n, t, optimizedCount, quarterSquare, exteriorMinimum]
  let r : ℤ := (p : ℤ) + s
  have hbound := countBound_integer h
  change (countBound (k.val + 6) p s : ℤ) =
    n * (n - 1) + 2 * r * (r - 1) + 2 * p * ((p : ℤ) + 1 - r) +
      4 * quarterSquare (n - r - 1) at hbound
  let gap := (p : ℤ) * ((p : ℤ) + 1 - r) + quarterSquare (r - 1)
  have hgap : (countBound (k.val + 6) p s : ℤ) = optimizedCount n r + 2 * gap := by
    rw [hbound]
    unfold optimizedCount gap
    ring
  have hquad := count_quadratic r p
  change 0 ≤ gap ∧ (gap = 0 ↔ _) at hquad
  have hmin := optimizedCount_minimum hleft hright r
  have heq : (countBound (k.val + 6) p s = exteriorMinimum k) ↔
      r = t ∧ (p = (t - 1) / 2 ∨ p = t / 2) := by
    rw [← Nat.cast_inj (R := ℤ), hgap, ← hvalue]
    constructor
    · intro he
      have hr := hmin.2.mp (by have := hquad.1; have := hmin.1; omega)
      exact ⟨hr, hr ▸ hquad.2.mp (by have := hquad.1; have := hmin.1; omega)⟩
    · rintro ⟨hr, hp⟩
      rw [hquad.2.mpr (hr.symm ▸ hp), hmin.2.mpr hr]
      ring
  refine ⟨?_, heq.trans ?_⟩
  · rw [← Nat.cast_le (α := ℤ), hgap, ← hvalue]
    have := hquad.1
    have := hmin.1
    omega
  · fin_cases k <;> norm_num [n, t, r, minimizingCounts] <;> omega

private theorem attaining_assignment (p s d : ℕ) (hp : p ≤ 2) :
    let a := @attainingChannels p s (p + s + d)
    Function.Injective a ∧ Antitone (slope ∘ a) ∧ highCount a = p ∧ twoCount a = s ∧
      assignmentCost a Fin.val Fin.val (Equiv.refl _) (Equiv.refl _) =
        countBound (p + s + d) p s := by
  let a := @attainingChannels p s (p + s + d)
  change Function.Injective a ∧ Antitone (slope ∘ a) ∧ highCount a = p ∧ twoCount a = s ∧ _
  have first (i : Fin (p + s + d)) (hi : i.val < p) :
      slope (a i) = 3 ∧ base (a i) = 2 := by
    simp only [a, attainingChannels, ite_eq_left hi]
    split <;> exact ⟨rfl, rfl⟩
  have middle (i : Fin (p + s + d)) (hi : p ≤ i.val) (hj : i.val < p + s) :
      a i = .outer 0 (i.val - p) := by
    simp [a, attainingChannels, Nat.not_lt.mpr hi, hj]
  have last (i : Fin (p + s + d)) (hi : p + s ≤ i.val) :
      slope (a i) = 1 ∧ degreeCode (a i) = i.val - (p + s) := by
    have hpi : ¬ i.val < p := by omega
    by_cases parity : (i.val - (p + s)) % 2 = 0 <;>
      simp only [a, attainingChannels, ite_eq_right hpi, ite_eq_right (Nat.not_lt.mpr hi),
        parity, ↓reduceIte, slope, degreeCode, Nat.mul_zero, Nat.zero_add, true_and] <;> omega
  have slopes (i : Fin (p + s + d)) :
      slope (a i) = if i.val < p then 3 else if i.val < p + s then 2 else 1 := by
    split_ifs with hi hj
    · exact (first i hi).1
    · rw [middle i (by omega) hj]
      rfl
    · exact (last i (by omega)).1
  have high_iff (i : Fin (p + s + d)) : 3 ≤ slope (a i) ↔ i.val < p := by
    rw [slopes]
    split_ifs <;> omega
  have two_iff (i : Fin (p + s + d)) : slope (a i) = 2 ↔ p ≤ i.val ∧ i.val < p + s := by
    rw [slopes]
    split_ifs <;> omega
  have hfirst (i : Fin p) : ((i.castAdd s).castAdd d).val < p := i.isLt
  have hmiddle (i : Fin s) : p ≤ ((i.natAdd p).castAdd d).val ∧
      ((i.natAdd p).castAdd d).val < p + s := by
    change p ≤ p + i.val ∧ p + i.val < p + s
    omega
  have hlast (i : Fin d) : p + s ≤ (i.natAdd (p + s)).val := by
    change p + s ≤ p + s + i.val
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    apply Fin.ext
    have hs := congrArg slope hij
    have hc := congrArg degreeCode hij
    by_cases hi : i.val < p
    · have hj := (high_iff j).mp (hs ▸ (high_iff i).mpr hi)
      change a i = a j at hij
      simp only [a, attainingChannels, ite_eq_left hi, ite_eq_left hj] at hij
      split at hij <;> split at hij <;> simp_all
      omega
    · by_cases hm : i.val < p + s
      · have hmi := (two_iff i).mpr ⟨by omega, hm⟩
        have hmj := (two_iff j).mp (hs ▸ hmi)
        rw [middle i (by omega) hm, middle j hmj.1 hmj.2] at hc
        simp only [degreeCode] at hc
        omega
      · have hli := last i (by omega)
        have hlj : p + s ≤ j.val := by
          have hj : slope (a j) = 1 := hs ▸ hli.1
          rw [slopes] at hj
          split_ifs at hj <;> omega
        rw [hli.2, (last j hlj).2] at hc
        omega
  · intro i j hij
    change slope (a j) ≤ slope (a i)
    have hij' : i.val ≤ j.val := hij
    rw [slopes, slopes]
    split_ifs <;> omega
  · rw [highCount, show #{i | 3 ≤ slope (a i)} = ∑ i, if 3 ≤ slope (a i) then 1 else 0 by
      simpa only [Nat.cast_id, id_eq] using
        (sum_boole (R := ℕ) (fun i => 3 ≤ slope (a i)) univ).symm,
      Fin.sum_univ_add, Fin.sum_univ_add]
    simp [high_iff]
    intro i
    omega
  · rw [twoCount, show #{i | slope (a i) = 2} = ∑ i, if slope (a i) = 2 then 1 else 0 by
      simpa only [Nat.cast_id, id_eq] using
        (sum_boole (R := ℕ) (fun i => slope (a i) = 2) univ).symm,
      Fin.sum_univ_add, Fin.sum_univ_add]
    simp [two_iff]
  · change assignmentCost a _ _ _ _ = _
    have hcost : assignmentCost a Fin.val Fin.val (Equiv.refl _) (Equiv.refl _) =
        ∑ i, (base (a i) + 2 * i.val * slope (a i)) := by
      simp only [assignmentCost, Equiv.refl_apply, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [hcost, countBound_split, Fin.sum_univ_add, Fin.sum_univ_add]
    refine congrArg₂ (· + ·) (congrArg₂ (· + ·) ?_ ?_) ?_
    · calc
        _ = ∑ i : Fin p, (2 + 3 * (2 * i.val)) := by
          apply sum_congr rfl
          intro i _
          obtain ⟨hq, hb⟩ := first _ (hfirst i)
          rw [hq, hb]
          change 2 + 2 * i.val * 3 = _
          ring
        _ = _ := by
          rw [sum_add_distrib, ← mul_sum]
          have h := sum_twice_offset p 0
          simp only [Nat.zero_add, Nat.mul_zero] at h
          rw [h]
          simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
          ring
    · calc
        _ = ∑ i : Fin s, (2 * i.val + 2 * (2 * (p + i.val))) := by
          apply sum_congr rfl
          intro i _
          rw [middle _ (hmiddle i).1 (hmiddle i).2, base_two _ (by rfl)]
          change 2 * (p + i.val - p) + 2 * (p + i.val) * 2 = _
          rw [Nat.add_sub_cancel_left]
          ring
        _ = _ := by
          have h := sum_twice_offset s 0
          simp only [Nat.zero_add, Nat.mul_zero] at h
          calc
            _ = (∑ i : Fin s, 2 * i.val) + 2 * (∑ i : Fin s, 2 * (p + i.val)) := by
              rw [sum_add_distrib, mul_sum]
            _ = _ := by rw [h, sum_twice_offset, Nat.mul_assoc]
    · calc
        _ = ∑ i : Fin d, (4 * (i.val / 2) + 2 * (p + s + i.val)) := by
          apply sum_congr rfl
          intro i _
          obtain ⟨hq, hc⟩ := last _ (hlast i)
          rw [base_one _ hq, hq, hc]
          change 4 * ((p + s + i.val - (p + s)) / 2) + 2 * (p + s + i.val) * 1 = _
          rw [Nat.add_sub_cancel_left, Nat.mul_one]
        _ = _ := by rw [sum_add_distrib, ← mul_sum, sum_twice_offset]

/-- At the five exterior sizes every assignment obeys the stated minimum plus its offset
excess. The count bound has precisely the listed minimizing pairs and every listed pair
is attained by distinct channels at the initial offsets in decreasing slope order. -/
theorem exterior_assignment_minima (k : Fin 5) :
    let n := k.val + 6
    (∀ p s : ℕ, p + s ≤ n →
      exteriorMinimum k ≤ countBound n p s ∧
      (countBound n p s = exteriorMinimum k ↔ minimizingCounts k p s)) ∧
    (∀ (channels : Fin n → Channel) (rows cols : Fin n → ℕ),
      Function.Injective channels → StrictMono rows → StrictMono cols →
      ∀ rowPerm colPerm : Equiv.Perm (Fin n),
        exteriorMinimum k + offsetExcess rows cols ≤
          assignmentCost channels rows cols rowPerm colPerm) ∧
    (∀ p s : ℕ, minimizingCounts k p s →
      ∃ channels : Fin n → Channel,
        Function.Injective channels ∧ Antitone (slope ∘ channels) ∧
        highCount channels = p ∧ twoCount channels = s ∧
        assignmentCost channels Fin.val Fin.val (Equiv.refl _) (Equiv.refl _) =
          exteriorMinimum k) := by
  dsimp only
  refine ⟨count_minimum k, ?_, ?_⟩
  · intro channels rows cols hi hr hc rowPerm colPerm
    obtain ⟨σ, hs⟩ := sorted_assignment channels
    obtain ⟨h₁, h₂, h₃, _⟩ :=
      weighted_assignment_bound channels rows cols hi hr hc σ rowPerm colPerm hs
    have h₀ := (count_minimum k _ _ (two_cuts_le channels)).1
    exact (Nat.add_le_add_right (h₀.trans h₁) _).trans (h₂.trans h₃)
  · intro p s h
    have hk := k.isLt
    have bounds : p ≤ 2 ∧ p + s ≤ k.val + 6 := by
      unfold minimizingCounts at h
      split at h <;> (try split at h) <;> omega
    have hcost := (count_minimum k p s bounds.2).2.mpr h
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le bounds.2
    have hw := attaining_assignment p s d bounds.1
    simp only at hw
    rw [← hd] at hw
    obtain ⟨hi, ha, hp, hs, he⟩ := hw
    exact ⟨attainingChannels p s, hi, ha, hp, hs, he.trans hcost⟩

end D5.S3.Analytic.Fourier.CauchyPositiveRayChannelGrading
