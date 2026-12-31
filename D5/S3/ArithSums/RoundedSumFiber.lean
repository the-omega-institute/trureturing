/- GID: D5/S3/ArithSums/RoundedSumFiber
   generality: G
   mirror-B: D5/B/S3/ArithSums/RoundedSumFiber
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact maximal fibers of the rounded rank-one integer sum map. -/

import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Rat.Floor
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The sharp fiber bound for nearest rounding after adding a common integer sum. -/

namespace D5.S3.ArithSums.RoundedSumFiber

open Finset
open scoped BigOperators Classical

noncomputable section

private def fiberCount {A G : Type*} [Fintype A] [AddCommGroup G] [DecidableEq G]
    (f : A → G) (n : ℕ) (r : G) : ℕ :=
  Fintype.card {x : Fin n → A // (∑ i, f (x i)) = r}

private theorem count_succ {A G : Type*} [Fintype A] [AddCommGroup G] [DecidableEq G]
    (f : A → G) (n : ℕ) (r : G) :
    fiberCount f (n + 1) r = ∑ a, fiberCount f n (r - f a) := by
  let equiv : {x : Fin (n + 1) → A // (∑ i, f (x i)) = r} ≃
      Σ a : A, {x : Fin n → A // (∑ i, f (x i)) = r - f a} :=
    { toFun x := ⟨x.val 0, fun i => x.val i.succ, by
        have h := x.property
        rw [Fin.sum_univ_succ] at h
        exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)⟩
      invFun z := ⟨Fin.cons z.1 z.2.val, by
        rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero, Fin.cons_succ, z.2.property]
        abel⟩
      left_inv x := by apply Subtype.ext; exact Fin.cons_self_tail _
      right_inv z := by
        obtain ⟨a, x⟩ := z
        congr }
  rw [fiberCount, Fintype.card_congr equiv, Fintype.card_sigma]
  rfl

private theorem count_total {A G : Type*} [Fintype A] [Fintype G] [AddCommGroup G]
    [DecidableEq G] (f : A → G) (n : ℕ) :
    (∑ r, fiberCount f n r) = Fintype.card A ^ n := by
  unfold fiberCount
  rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv
    (fun x : Fin n → A => ∑ i, f (x i))), Fintype.card_pi]
  simp

private abbrev Mod (m : ℕ) := ZMod (m + 1)

private def letters (m : ℕ) (i : Fin (2 * m)) : Mod m := (i.val : Mod m)

private def missing (m : ℕ) (b : Bool) : Mod m := if b then -1 else -2

private abbrev words (m n : ℕ) (r : Mod m) := fiberCount (letters m) n r

private abbrev gaps (m n : ℕ) (r : Mod m) := fiberCount (missing m) n r

private theorem one_cycle (m : ℕ) (r : Mod m) (f : Mod m → ℤ) :
    (∑ i ∈ range (m + 1), f (r - (i : Mod m))) = ∑ z, f z := by
  rw [← Fin.sum_univ_eq_sum_range]
  let e : Fin (m + 1) ≃ Mod m :=
    (ZMod.finEquiv (m + 1)).toEquiv.trans (Equiv.subLeft r)
  refine Fintype.sum_equiv e _ f ?_
  intro x
  change f (r - (x.val : Mod m)) = f (r - ZMod.finEquiv (m + 1) x)
  congr 2
  change (x.val : ZMod (m + 1)) = x
  exact (ZMod.natCast_val (R := Mod m) (n := m + 1) x).trans (ZMod.cast_id (m + 1) x)

private theorem two_cycles (m : ℕ) (r : Mod m) (f : Mod m → ℤ) :
    (∑ i : Fin (2 * m), f (r - (i.val : Mod m))) + f (r + 2) + f (r + 1) =
      2 * ∑ z, f z := by
  rw [Fin.sum_univ_eq_sum_range (fun i => f (r - (i : Mod m)))]
  have hz : (((m + 1 : ℕ) : Mod m)) = 0 := ZMod.natCast_self _
  have h₁ : (((2 * m + 1 : ℕ) : Mod m)) = -1 := by
    push_cast at hz ⊢
    linear_combination 2 * hz
  have h₂ : (((2 * m : ℕ) : Mod m)) = -2 := by
    push_cast at hz ⊢
    linear_combination 2 * hz
  have expansion :
      (∑ i ∈ range ((2 * m + 1) + 1), f (r - (i : Mod m))) =
        (∑ i ∈ range (2 * m), f (r - (i : Mod m))) + f (r + 2) + f (r + 1) := by
    rw [Finset.sum_range_succ, Finset.sum_range_succ, h₁, h₂, sub_neg_eq_add, sub_neg_eq_add]
  rw [← expansion, show (2 * m + 1) + 1 = (m + 1) + (m + 1) by omega,
    Finset.sum_range_add]
  simp only [Nat.cast_add, hz, zero_add, one_cycle]
  ring

private theorem words_recur (m n : ℕ) (r : Mod m) :
    (words m (n + 1) r : ℤ) + words m n (r + 2) + words m n (r + 1) =
      2 * ((2 * m : ℕ) : ℤ) ^ n := by
  unfold words
  rw [count_succ, Nat.cast_sum]
  have h := two_cycles m r (fun z => (words m n z : ℤ))
  change (∑ v : Fin (2 * m), (words m n (r - (v.val : Mod m)) : ℤ)) +
    words m n (r + 2) + words m n (r + 1) =
      2 * ((2 * m : ℕ) : ℤ) ^ n
  rw [h, ← Nat.cast_sum]
  unfold words
  rw [count_total, Fintype.card_fin, Nat.cast_pow]

private theorem gaps_recur (m n : ℕ) (r : Mod m) :
    gaps m (n + 1) r = gaps m n (r + 2) + gaps m n (r + 1) := by
  unfold gaps
  rw [count_succ, Fintype.sum_bool]
  simp [missing, add_comm]

private theorem zero_count {A G : Type*} [Fintype A] [AddCommGroup G] [DecidableEq G]
    (f : A → G) (r : G) : fiberCount f 0 r = if r = 0 then 1 else 0 := by
  classical
  rw [fiberCount]
  simp only [Finset.univ_eq_empty, sum_empty]
  by_cases h : r = 0
  · subst r
    let _ : Unique {x : Fin 0 → A // (0 : G) = 0} :=
      ⟨⟨fun x => Fin.elim0 x, rfl⟩, fun _ => Subtype.ext (funext fun x => Fin.elim0 x)⟩
    simp
  · let _ : IsEmpty {x : Fin 0 → A // (0 : G) = r} := ⟨fun x => h x.property.symm⟩
    simp [h]

private theorem signed_count (m n : ℕ) (r : Mod m) :
    ((m + 1 : ℕ) : ℤ) * (words m n r : ℤ) = ((2 * m : ℕ) : ℤ) ^ n +
      (-1 : ℤ) ^ n * (((m + 1 : ℕ) : ℤ) * (gaps m n r : ℤ) - (2 : ℤ) ^ n) := by
  induction n generalizing r with
  | zero =>
      unfold words gaps
      simp only [zero_count, pow_zero, one_mul]
      split <;> ring
  | succ n ih =>
      have recWords := words_recur m n r
      have a := ih (r + 2)
      have b := ih (r + 1)
      rw [gaps_recur, Nat.cast_add]
      simp only [pow_succ]
      push_cast at recWords a b ⊢
      linear_combination ((m : ℤ) + 1) * recWords - a - b


private def truePositions {n : ℕ} (x : Fin n → Bool) : Finset (Fin n) :=
  Finset.univ.filter (fun i => x i = true)

private theorem gaps_sum (m n : ℕ) (x : Fin n → Bool) :
    (∑ i, missing m (x i)) = -2 * (n : Mod m) + ((truePositions x).card : Mod m) := by
  have h (i : Fin n) : missing m (x i) =
      (-2 : Mod m) + if x i = true then 1 else 0 := by
    cases x i <;> simp [missing]; ring
  simp only [h, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  unfold truePositions
  rw [nsmul_eq_mul, mul_comm (n : Mod m) (-2),
    ← Finset.sum_filter]
  simp

private theorem shift_nat (m : ℕ) (f : Fin m → Bool) (k : ℕ) (hk : k ≤ m) :
    (∑ i, missing m (f i)) = -2 * (m : Mod m) + (k : Mod m) ↔ (truePositions f).card = k := by
  rw [gaps_sum, add_left_cancel_iff]
  constructor
  · intro h
    have he := congrArg ZMod.val h
    simp only [ZMod.val_natCast] at he
    have hb : (truePositions f).card ≤ m := by
      unfold truePositions
      simpa using Finset.card_filter_le Finset.univ (fun i => f i = true)
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at he
  · intro h
    rw [h]

private theorem gaps_as_choose (m k : ℕ) (hk : k ≤ m) :
    gaps m m (-2 * (m : Mod m) + (k : Mod m)) = m.choose k := by
  classical
  let e : {x : Fin m → Bool // (∑ i, missing m (x i)) = -2 * (m : Mod m) + (k : Mod m)} ≃
      ↥(Finset.univ.powersetCard k : Finset (Finset (Fin m))) :=
    { toFun x := ⟨truePositions x.val, Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, (shift_nat m x.val k hk).mp x.property⟩⟩
      invFun s := ⟨fun i => decide (i ∈ s.val), (shift_nat m _ k hk).mpr (by
        have he : truePositions (fun i => decide (i ∈ s.val)) = s.val := by
          ext i
          simp [truePositions]
        rw [he]
        exact (Finset.mem_powersetCard.mp s.property).2)⟩
      left_inv x := by
        apply Subtype.ext
        funext i
        change decide (i ∈ truePositions x.val) = x.val i
        simp [truePositions]
      right_inv s := by
        apply Subtype.ext
        ext i
        simp [truePositions] }
  unfold gaps fiberCount
  rw [Fintype.card_congr e, Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ,
    Fintype.card_fin]

private theorem all_gap_counts (m : ℕ) (r : Mod m) :
    ∃ k ≤ m, r = -2 * (m : Mod m) + (k : Mod m) ∧ gaps m m r = m.choose k := by
  let z := r - (-2 : Mod m) * (m : Mod m)
  let k := z.val
  have hk : k ≤ m := Nat.lt_succ_iff.mp (ZMod.val_lt z)
  have cast : (k : Mod m) = z := (ZMod.natCast_val z).trans (ZMod.cast_id _ z)
  have he : r = -2 * (m : Mod m) + (k : Mod m) := by rw [cast]; dsimp [z]; abel
  exact ⟨k, hk, he, he ▸ gaps_as_choose m k hk⟩

/-- The proposed exact maximum fiber size. -/
def bound (m : ℕ) : ℕ := ((2 * m) ^ m - 2 ^ m) / (m + 1) + m.choose (m / 2)

private theorem even_count (m : ℕ) (hm : 1 ≤ m) (he : Even m) (r : Mod m) :
    words m m r = ((2 * m) ^ m - 2 ^ m) / (m + 1) + gaps m m r := by
  have hd : 2 ^ m ≤ (2 * m) ^ m :=
    Nat.pow_le_pow_left (by omega) _
  have hp : ((-1 : ℤ) ^ m) = 1 := he.neg_one_pow
  have eq := signed_count m m r
  rw [hp, one_mul] at eq
  have hnat : (m + 1) * words m m r =
      (2 * m) ^ m - 2 ^ m + (m + 1) * gaps m m r := by
    zify [hd]
    push_cast at eq ⊢
    linarith
  have heq := congrArg (fun n : ℕ => n / (m + 1)) hnat
  rw [Nat.mul_div_cancel_left _ (Nat.succ_pos _),
    Nat.add_mul_div_left _ _ (Nat.succ_pos _)] at heq
  exact heq

private theorem words_le (m : ℕ) (hm : 1 ≤ m) (he : Even m) (r : Mod m) :
    words m m r ≤ bound m := by
  obtain ⟨k, _, _, hg⟩ := all_gap_counts m r
  rw [even_count m hm he r, bound, hg]
  exact Nat.add_le_add_left (Nat.choose_le_middle k m) _

private theorem words_center (m : ℕ) (hm : 1 ≤ m) (he : Even m) :
    words m m (-2 * (m : Mod m) + ((m / 2 : ℕ) : Mod m)) = bound m := by
  rw [even_count m hm he, gaps_as_choose m _ (Nat.div_le_self _ _), bound]


/-- Round to the nearest integer, resolving a half tie away from zero. -/
def awayRound (z : ℚ) : ℤ := if 0 ≤ z then round z else -round (-z)

private theorem rounding_interval (m : ℕ) (hm : 0 < m) (z y : ℤ) :
    awayRound ((z : ℚ) / (2 * (m : ℚ))) = y ↔
      (if 0 < y then 2 * (m : ℤ) * y - m else 2 * (m : ℤ) * y - m + 1) ≤ z ∧
      z < (if y < 0 then 2 * (m : ℤ) * y + m + 1 else 2 * (m : ℤ) * y + m) := by
  let d := 2 * (m : ℚ)
  have hd : 0 < d := by positivity
  have scale (r y : ℤ) :
      round ((r : ℚ) / d) = y ↔ 2 * (m : ℤ) * y - m ≤ r ∧
        r < 2 * (m : ℤ) * y + m := by
    rw [round_eq_iff]
    change ((y : ℚ) - 1 / 2 ≤ (r : ℚ) / d ∧ (r : ℚ) / d < (y : ℚ) + 1 / 2) ↔ _
    rw [le_div_iff₀ hd, div_lt_iff₀ hd]
    have lo : ((y : ℚ) - 1 / 2) * d = ((2 * (m : ℤ) * y - m : ℤ) : ℚ) := by
      push_cast
      dsimp [d]
      ring
    have hi : ((y : ℚ) + 1 / 2) * d = ((2 * (m : ℤ) * y + m : ℤ) : ℚ) := by
      push_cast
      dsimp [d]
      ring
    rw [lo, hi]
    exact_mod_cast (Iff.rfl :
      (2 * (m : ℤ) * y - m ≤ r ∧ r < 2 * (m : ℤ) * y + m) ↔
        (2 * (m : ℤ) * y - m ≤ r ∧ r < 2 * (m : ℤ) * y + m))
  change awayRound ((z : ℚ) / d) = y ↔ _
  by_cases hz : 0 ≤ z
  · have hq : 0 ≤ (z : ℚ) / d := div_nonneg (by exact_mod_cast hz) hd.le
    rw [awayRound, ite_eq_left hq, scale]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [ite_eq_right (not_lt_of_ge hy.le), ite_eq_left hy]
      have negative : 2 * (m : ℤ) * y + m < 0 := by
        have hy' : y ≤ -1 := by omega
        have hc := mul_le_mul_of_nonneg_left hy' (show 0 ≤ 2 * (m : ℤ) by positivity)
        have hm' : (0 : ℤ) < m := by exact_mod_cast hm
        linarith
      omega
    · simp only [lt_irrefl, ite_false, mul_zero, zero_sub, zero_add]
      omega
    · rw [ite_eq_left hy, ite_eq_right (not_lt_of_ge hy.le)]
  · have hz' : z < 0 := lt_of_not_ge hz
    have hn : ¬ 0 ≤ (z : ℚ) / d := not_le_of_gt (div_neg_of_neg_of_pos (by exact_mod_cast hz') hd)
    rw [awayRound, ite_eq_right hn, neg_eq_iff_eq_neg, ← neg_div,
      ← Int.cast_neg, scale]
    rcases lt_trichotomy y 0 with hy | rfl | hy
    · rw [ite_eq_right (not_lt_of_ge hy.le), ite_eq_left hy]
      have eq : 2 * (m : ℤ) * -y = -(2 * (m : ℤ) * y) := by ring
      rw [eq]
      omega
    · simp only [lt_irrefl, ite_false, neg_zero, mul_zero, zero_sub, zero_add]
      omega
    · rw [ite_eq_left hy, ite_eq_right (not_lt_of_ge hy.le)]
      have lower : 0 < 2 * (m : ℤ) * y - m := by
        have hy' : 1 ≤ y := by omega
        have hc := mul_le_mul_of_nonneg_left hy' (show 0 ≤ 2 * (m : ℤ) by positivity)
        have hm' : (0 : ℤ) < m := by exact_mod_cast hm
        linarith
      have eq : 2 * (m : ℤ) * -y = -(2 * (m : ℤ) * y) := by ring
      rw [eq]
      omega

/-- The rounded integer sum map in dimension `m`. -/
def rounded (m : ℕ) (x : Fin m → ℤ) (i : Fin m) : ℤ :=
  awayRound (((x i + ∑ j, x j : ℤ) : ℚ) / (2 * (m : ℚ)))

private def accumulated {m : ℕ} (x : Fin m → ℤ) (i : Fin m) : ℤ := x i + ∑ j, x j

private def lower (m : ℕ) (y : ℤ) : ℤ := 2 * (m : ℤ) * y - m + if 0 < y then 0 else 1

private theorem interval_short (m : ℕ) (hm : 0 < m) (z y : ℤ) :
    awayRound ((z : ℚ) / (2 * (m : ℚ))) = y →
      lower m y ≤ z ∧ z < lower m y + (2 * m : ℕ) := by
  intro h
  have hh := (rounding_interval m hm z y).mp h
  rcases lt_trichotomy y 0 with hy | rfl | hy
  · simp only [ite_eq_right (not_lt_of_ge hy.le), ite_eq_left hy] at hh
    simp only [lower, ite_eq_right (not_lt_of_ge hy.le), Nat.cast_mul, Nat.cast_ofNat]
    constructor
    · exact hh.1
    · convert hh.2 using 1
      ring
  · simp only [lt_irrefl, ite_false, mul_zero, zero_sub, zero_add, lower,
      Nat.cast_mul, Nat.cast_ofNat] at hh ⊢
    omega
  · simp only [ite_eq_left hy, ite_eq_right (not_lt_of_ge hy.le)] at hh
    simp only [lower, ite_eq_left hy, add_zero, Nat.cast_mul, Nat.cast_ofNat]
    constructor
    · exact hh.1
    · convert hh.2 using 1
      ring

private theorem positive_interval (m : ℕ) (hm : 0 < m) (z y : ℤ) (hy : 0 < y) :
    awayRound ((z : ℚ) / (2 * (m : ℚ))) = y ↔
      lower m y ≤ z ∧ z < lower m y + (2 * m : ℕ) := by
  rw [rounding_interval m hm]
  simp only [lower, ite_eq_left hy, ite_eq_right (not_lt_of_ge hy.le), add_zero,
    Nat.cast_mul, Nat.cast_ofNat]
  rw [show 2 * (m : ℤ) * y - m + 2 * m = 2 * (m : ℤ) * y + m by ring]

private theorem accum_sum {m : ℕ} (x : Fin m → ℤ) :
    (∑ i, accumulated x i) = (m + 1 : ℤ) * (∑ i, x i) := by
  simp only [accumulated, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

private theorem accum_injective {m : ℕ} : Function.Injective (@accumulated m) := by
  intro x y h
  have sums := congrArg (fun z : Fin m → ℤ => ∑ i, z i) h
  rw [accum_sum, accum_sum] at sums
  have e : (∑ i, x i) = ∑ i, y i :=
    (mul_left_cancel₀ (by positivity : (m + 1 : ℤ) ≠ 0) sums)
  funext i
  have he := congrFun h i
  change x i + ∑ j, x j = y i + ∑ j, y j at he
  rw [e] at he
  exact add_right_cancel he

private def recover {m : ℕ} (z : Fin m → ℤ) (i : Fin m) : ℤ :=
  z i - (∑ j, z j) / (m + 1)

private theorem accum_recover {m : ℕ} (z : Fin m → ℤ) (h : ((m + 1 : ℕ) : ℤ) ∣ ∑ i, z i) :
    accumulated (recover z) = z := by
  let c : ℤ := (∑ i, z i) / (m + 1)
  have he : c * (m + 1 : ℤ) = ∑ i, z i := by
    apply Int.ediv_mul_cancel
    push_cast at h
    exact h
  have sum : (∑ i, recover z i) = c := by
    unfold recover
    rw [Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (∑ i, z i) - (m : ℤ) * c = c
    rw [← he]
    ring
  funext i
  change z i - c + (∑ i, recover z i) = z i
  rw [sum]
  ring


private abbrev Fiber (m : ℕ) (y : Fin m → ℤ) := {x : Fin m → ℤ // rounded m x = y}

private def residue (m : ℕ) (y : Fin m → ℤ) : Mod m :=
  -(↑(∑ i, lower m (y i) : ℤ) : Mod m)

private abbrev RowWords (m : ℕ) (r : Mod m) :=
  {w : Fin m → Fin (2 * m) // (∑ i, letters m (w i)) = r}

private def gridPoint (m : ℕ) (y : Fin m → ℤ) (w : Fin m → Fin (2 * m)) (i : Fin m) :
    ℤ := lower m (y i) + (w i).val

private theorem grid_mod (m : ℕ) (y : Fin m → ℤ) (w : Fin m → Fin (2 * m)) :
    (∑ i, letters m (w i)) = residue m y ↔
      ((m + 1 : ℕ) : ℤ) ∣ ∑ i, gridPoint m y w i := by
  rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
  simp only [residue, gridPoint, letters, Int.cast_sum, Int.cast_add, Int.cast_natCast,
    Finset.sum_add_distrib]
  rw [eq_neg_iff_add_eq_zero, add_comm (∑ i, ((w i).val : Mod m))]

private def normalize (m : ℕ) (hm : 0 < m) (y : Fin m → ℤ) (x : Fiber m y) (i : Fin m) :
    Fin (2 * m) := by
  have eq : awayRound ((accumulated x.val i : ℚ) / (2 * (m : ℚ))) = y i :=
    congrFun x.property i
  have h := interval_short m hm _ _ eq
  refine ⟨(accumulated x.val i - lower m (y i)).toNat, ?_⟩
  rw [Int.toNat_lt (by omega)]
  omega

private theorem normalized_point (m : ℕ) (hm : 0 < m) (y : Fin m → ℤ) (x : Fiber m y) :
    gridPoint m y (normalize m hm y x) = accumulated x.val := by
  funext i
  have eq : awayRound ((accumulated x.val i : ℚ) / (2 * (m : ℚ))) = y i :=
    congrFun x.property i
  have h := (interval_short m hm _ _ eq).1
  change lower m (y i) + ((accumulated x.val i - lower m (y i)).toNat : ℤ) =
    accumulated x.val i
  rw [Int.toNat_of_nonneg (by omega)]
  omega

private def fiberToWords (m : ℕ) (hm : 0 < m) (y : Fin m → ℤ) :
    Fiber m y → RowWords m (residue m y) :=
  fun x => ⟨normalize m hm y x, (grid_mod m y _).mpr (by
    rw [normalized_point, accum_sum]
    push_cast
    exact dvd_mul_right _ _)⟩

private theorem fiber_injective (m : ℕ) (hm : 0 < m) (y : Fin m → ℤ) :
    Function.Injective (fiberToWords m hm y) := by
  intro x x' eq
  apply Subtype.ext
  apply accum_injective
  have h := congrArg (fun z : RowWords m (residue m y) => gridPoint m y z.val) eq
  change gridPoint m y (normalize m hm y x) = gridPoint m y (normalize m hm y x') at h
  rwa [normalized_point, normalized_point] at h

private theorem fiber_surjective (m : ℕ) (hm : 0 < m) (y : Fin m → ℤ)
    (hy : ∀ i, 0 < y i) :
    Function.Surjective (fiberToWords m hm y) := by
  intro w
  let z := gridPoint m y w.val
  have hj : ((m + 1 : ℕ) : ℤ) ∣ ∑ i, z i := (grid_mod m y w.val).mp w.property
  let x := recover z
  have he : accumulated x = z := accum_recover z hj
  have hx : rounded m x = y := by
    funext i
    change awayRound ((accumulated x i : ℚ) / (2 * (m : ℚ))) = y i
    rw [he, positive_interval m hm _ _ (hy i)]
    have l := (w.val i).isLt
    change lower m (y i) ≤ lower m (y i) + ((w.val i).val : ℤ) ∧
      lower m (y i) + ((w.val i).val : ℤ) < lower m (y i) + (2 * m : ℕ)
    omega
  refine ⟨⟨x, hx⟩, ?_⟩
  apply Subtype.ext
  funext i
  apply Fin.ext
  have h := congrFun (normalized_point m hm y (⟨x, hx⟩ : Fiber m y)) i
  change gridPoint m y (normalize m hm y (⟨x, hx⟩ : Fiber m y)) i = accumulated x i at h
  rw [he] at h
  change lower m (y i) + ((normalize m hm y (⟨x, hx⟩ : Fiber m y) i).val : ℤ) =
    lower m (y i) + ((w.val i).val : ℤ) at h
  exact_mod_cast add_left_cancel h

private theorem card_words (m : ℕ) (r : Mod m) :
    Nat.card (RowWords m r) = words m m r := by
  rw [Nat.card_eq_fintype_card]
  rfl

/-- A positive constant output attaining the bound in every even dimension at least two. -/
def maximizingLabel (m : ℕ) : ℤ := (m / 2 : ℕ) * ((m / 2 : ℕ) + 1)

private theorem label_pos (m : ℕ) (hm : 2 ≤ m) : 0 < maximizingLabel m := by
  have h : 0 < m / 2 := by omega
  unfold maximizingLabel
  positivity

private theorem maximizing_residue (m : ℕ) (hm : 2 ≤ m) (he : Even m) :
    residue m (fun _ => maximizingLabel m) =
      -2 * (m : Mod m) + ((m / 2 : ℕ) : Mod m) := by
  let d := m / 2
  have h₀ : 2 * d = m := by
    have h := Nat.even_iff.mp he
    dsimp [d]
    omega
  have h₁ : (m : Mod m) = -1 := eq_neg_iff_add_eq_zero.mpr (ZMod.natCast_self' m)
  have hd : 2 * (d : Mod m) = -1 := by
    have h := congrArg (fun z : ℕ => (z : Mod m)) h₀
    exact (by exact_mod_cast h : 2 * (d : Mod m) = (m : Mod m)).trans h₁
  have h₂ : 2 * (d : Mod m) * ((d : Mod m) + 1) = d := by
    linear_combination (d : Mod m) * hd
  have lower_eq : lower m (maximizingLabel m) =
      2 * (m : ℤ) * maximizingLabel m - m := by
    unfold lower
    rw [ite_eq_left (label_pos m hm), add_zero]
  unfold residue
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [lower_eq]
  simp only [Int.cast_mul, Int.cast_sub, Int.cast_natCast, Int.cast_ofNat, maximizingLabel,
    Int.cast_add, Int.cast_one]
  change -((m : Mod m) * (2 * (m : Mod m) * ((d : Mod m) * ((d : Mod m) + 1)) - (m : Mod m))) =
    -2 * (m : Mod m) + (d : Mod m)
  rw [h₁]
  linear_combination -h₂ - hd

/-- Every fiber is finite and bounded by the sharp count; the explicit positive constant
label realizes the bound. -/
theorem sharp_fiber (m : ℕ) (hm : 2 ≤ m) (he : Even m) :
    (∀ y : Fin m → ℤ, Finite (Fiber m y) ∧ Nat.card (Fiber m y) ≤ bound m) ∧
      0 < maximizingLabel m ∧
      Nat.card (Fiber m (fun _ => maximizingLabel m)) = bound m := by
  have hp : 0 < m := by omega
  constructor
  · intro y
    have hf := fiber_injective m hp y
    refine ⟨Finite.of_injective (fiberToWords m hp y) hf, ?_⟩
    have h := Nat.card_le_card_of_injective (fiberToWords m hp y) hf
    rw [card_words] at h
    exact h.trans (words_le m hp he _)
  · refine ⟨label_pos m hm, ?_⟩
    let y := fun _ : Fin m => maximizingLabel m
    let e : Fiber m y ≃ RowWords m (residue m y) :=
      Equiv.ofBijective (fiberToWords m hp y)
        ⟨fiber_injective m hp y, fiber_surjective m hp y (fun _ => label_pos m hm)⟩
    rw [Nat.card_congr e, card_words]
    change words m m (residue m (fun _ => maximizingLabel m)) = bound m
    rw [maximizing_residue m hm he, words_center m hp he]

/-- The maximum across a fiber of the difference in a specified coordinate. -/
def coordinateBound (m : ℕ) : ℤ := (2*(m : ℤ)-1)^2 / ((m : ℤ)+1)

private theorem accum_diff_bound {m : ℕ} (hm : 0 < m) {x x' : Fin m → ℤ}
    (h : rounded m x = rounded m x') (i : Fin m) :
    |accumulated x i - accumulated x' i| ≤ 2*(m : ℤ)-1 := by
  have el := interval_short m hm (accumulated x i) (rounded m x i) rfl
  have er := interval_short m hm (accumulated x' i) (rounded m x i) (congrFun h i).symm
  push_cast at el er
  exact abs_le.mpr ⟨by omega, by omega⟩

private theorem sum_difference {m : ℕ} (x x' : Fin m → ℤ) (i : Fin m) :
    ((m : ℤ)+1)*(x i-x' i) =
      (m : ℤ)*(accumulated x i-accumulated x' i) -
        ∑ j ∈ Finset.univ.erase i, (accumulated x j-accumulated x' j) := by
  have h := Finset.sum_erase_add (Finset.univ : Finset (Fin m))
    (fun j => accumulated x j-accumulated x' j) (Finset.mem_univ i)
  have hs : (∑ j, (accumulated x j-accumulated x' j)) =
      ((m : ℤ)+1)*(∑ j, x j) - ((m : ℤ)+1)*(∑ j, x' j) := by
    rw [Finset.sum_sub_distrib, accum_sum, accum_sum]
  rw [hs] at h
  unfold accumulated at h ⊢
  linear_combination h

private theorem coord_upper (m : ℕ) (hm : 2 ≤ m) {x x' : Fin m → ℤ}
    (h : rounded m x = rounded m x') (i : Fin m) :
    |x i-x' i| ≤ coordinateBound m := by
  let p : ℤ := 2*(m : ℤ)-1
  have he (x x' : Fin m → ℤ) (h : rounded m x = rounded m x') :
      x i-x' i ≤ coordinateBound m := by
    have hb := accum_diff_bound (by omega : 0 < m) h i
    have hbi : accumulated x i-accumulated x' i ≤ p := (abs_le.mp hb).2
    have hs : ∑ j ∈ Finset.univ.erase i, -p ≤
        ∑ j ∈ Finset.univ.erase i, (accumulated x j-accumulated x' j) :=
      Finset.sum_le_sum (fun j _ => (abs_le.mp (accum_diff_bound (by omega : 0 < m) h j)).1)
    simp only [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] at hs
    rw [Nat.cast_sub (by omega : 1 ≤ m)] at hs
    push_cast at hs
    have hh := mul_le_mul_of_nonneg_left hbi (by positivity : 0 ≤ (m : ℤ))
    unfold coordinateBound
    apply (Int.le_ediv_iff_mul_le (by positivity : 0 < (m : ℤ)+1)).mpr
    rw [mul_comm, sum_difference]
    dsimp [p] at hs hh
    linarith
  have h₁ := he x x' h
  have h₂ := he x' x h.symm
  exact abs_le.mpr ⟨by linarith, h₁⟩

private theorem single_upper (m : ℕ) (hm : 0 < m) {x x' : Fin m → ℤ}
    (h : rounded m x = rounded m x') (i : Fin m)
    (hoff : ∀ j, j ≠ i → x j = x' j) :
    |x i-x' i| ≤ (m : ℤ)-1 := by
  have hs : (∑ j, x j) - (∑ j, x' j) = x i-x' i := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have he : (∑ j ∈ Finset.univ.erase i, (x j-x' j)) = 0 :=
      Finset.sum_eq_zero (fun j hj => sub_eq_zero.mpr (hoff j (Finset.mem_erase.mp hj).1))
    rw [he, zero_add]
  have hacc : accumulated x i-accumulated x' i = 2*(x i-x' i) := by
    unfold accumulated
    linarith
  have hb := accum_diff_bound (by omega : 0 < m) h i
  rw [hacc, abs_mul, abs_of_nonneg (by decide : (0 : ℤ) ≤ 2)] at hb
  omega

private theorem realize_change (m : ℕ) (hm : 2 ≤ m) (he : Even m) (i : Fin m)
    (δ : Fin m → ℤ) (hδ : ∀ j, |δ j| ≤ 2*(m : ℤ)-1)
    (hdiv : ((m+1 : ℕ) : ℤ) ∣ ∑ j, δ j) :
    ∃ x x' : Fin m → ℤ, rounded m x = rounded m x' ∧
      (∀ j, 0 < rounded m x j) ∧ ∀ j, accumulated x j - accumulated x' j = δ j := by
  let w (j : Fin m) := max 0 (-δ j)
  let A : ℤ := (m : ℤ)^2 + ∑ j, w j
  let k : ℤ := ((m / 2 : ℕ) + 1 : ℤ) * A
  have ha : 0 ≤ A := add_nonneg (sq_nonneg _) (sum_nonneg fun _ _ => le_max_left _ _)
  have hk : 0 ≤ k := mul_nonneg (by positivity) ha
  let y (j : Fin m) : ℤ := 1 + if j = i then k else 0
  have hy (j : Fin m) : 0 < y j := by unfold y; split <;> omega
  let z (j : Fin m) := lower m (y j) + w j
  have hz : ((m+1 : ℕ) : ℤ) ∣ ∑ j, z j := by
    have h2 : 2 * ((m / 2 : ℕ) : ℤ) = m := by
      have h := Nat.even_iff.mp he
      omega
    have hsum : (∑ j, z j) = A + 2*(m : ℤ)*k := by
      have hpoint (j : Fin m) : z j =
          (m : ℤ) + (if j = i then 2*(m : ℤ)*k else 0) + w j := by
        unfold z lower y
        rw [ite_eq_left (hy j)]
        split <;> ring
      simp only [hpoint, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
        sum_ite_eq', mem_univ, ite_true]
      unfold A
      ring
    rw [hsum]
    refine ⟨((m : ℤ)+1)*A, ?_⟩
    push_cast
    unfold k
    linear_combination (m : ℤ)*A*h2
  have hz' : ((m+1 : ℕ) : ℤ) ∣ ∑ j, (z j + δ j) := by
    rw [sum_add_distrib]
    exact dvd_add hz hdiv
  let x := recover (fun j => z j + δ j)
  let x' := recover z
  have hx : accumulated x = fun j => z j + δ j := accum_recover _ hz'
  have hx' : accumulated x' = z := accum_recover _ hz
  have hround (a : Fin m → ℤ) (h : ∀ j, lower m (y j) ≤ accumulated a j ∧
      accumulated a j < lower m (y j) + (2*m : ℕ)) : rounded m a = y :=
    funext fun j => (positive_interval m (by omega) _ _ (hy j)).mpr (h j)
  have h₁ : rounded m x = y := by
    apply hround
    intro j
    rw [hx]
    have h := abs_le.mp (hδ j)
    unfold z w
    push_cast
    omega
  have h₂ : rounded m x' = y := by
    apply hround
    intro j
    rw [hx']
    have h := abs_le.mp (hδ j)
    unfold z w
    push_cast
    omega
  refine ⟨x,x',h₁.trans h₂.symm,h₁.symm ▸ hy,fun j => ?_⟩
  rw [hx,hx']
  exact add_sub_cancel_left _ _


private theorem coord_attains (m : ℕ) (hm : 2 ≤ m) (he : Even m) (i : Fin m) :
    ∃ x x' : Fin m → ℤ, rounded m x = rounded m x' ∧
      (∀ j, 0 < rounded m x j) ∧ x i-x' i = coordinateBound m := by
  classical
  let _ : Nontrivial (Fin m) := Fin.nontrivial_iff_two_le.mpr hm
  obtain ⟨j,hji⟩ := exists_ne i
  let p : ℤ := 2*(m : ℤ)-1
  let q : ℤ := (m : ℤ)+1
  let s : ℤ := (2-(m : ℤ))*p
  let r : ℤ := -s % q
  let δ (k : Fin m) : ℤ := -p + (if k = i then 2*p else 0) + (if k = j then r else 0)
  have hq : 0 < q := by positivity
  have hr : 0 ≤ r := Int.emod_nonneg _ hq.ne'
  have hrlt : r < q := Int.emod_lt_of_pos _ hq
  have hrp : r ≤ p := by dsimp [p,q] at *; omega
  have hp : 0 ≤ p := by dsimp [p]; omega
  have hdi : δ i = p := by simp [δ, Ne.symm hji]; ring
  have hd (k : Fin m) : |δ k| ≤ 2*(m : ℤ)-1 := by
    change |δ k| ≤ p
    apply abs_le.mpr
    unfold δ
    split <;> split <;> simp_all <;> omega
  have hsum : (∑ k, δ k) = s + r := by
    simp only [δ, sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      sum_ite_eq', mem_univ, ite_true]
    unfold s
    ring
  have hmod : r + q*((-s)/q) = -s := Int.emod_add_mul_ediv _ _
  have hdiv : ((m+1 : ℕ) : ℤ) ∣ ∑ k, δ k := by
    rw [hsum]
    change q ∣ s+r
    exact ⟨-((-s)/q), by linear_combination hmod⟩
  obtain ⟨x,x',hround,hpos,hchange⟩ := realize_change m hm he i δ hd hdiv
  refine ⟨x,x',hround,hpos,?_⟩
  have hcalc : q*(x i-x' i) = p^2-r := by
    have heq := sum_difference x x' i
    simp only [hchange] at heq
    have hsum' := sum_erase_add univ δ (mem_univ i)
    rw [hsum,hdi] at hsum'
    rw [hdi] at heq
    simp only [q] at *
    dsimp [p,s] at heq hsum' ⊢
    have hcomb : ((m : ℤ)+1)*(x i-x' i) = (2*(m : ℤ)-1)^2-r := by
      linear_combination heq - hsum'
    exact hcomb
  unfold coordinateBound
  change x i - x' i = p^2/q
  apply le_antisymm
  · apply (Int.le_ediv_iff_mul_le hq).mpr
    rw [mul_comm,hcalc]
    omega
  · have hlt : p^2/q < (x i-x' i)+1 := by
      apply (Int.ediv_lt_iff_lt_mul hq).mpr
      rw [add_mul,mul_comm (x i-x' i),hcalc,one_mul]
      omega
    omega

private theorem single_attains (m : ℕ) (hm : 0 < m) (i : Fin m) :
    ∃ x x' : Fin m → ℤ, rounded m x = rounded m x' ∧
      (∀ j, rounded m x j = 1) ∧
      (∀ j, j ≠ i → x j = x' j) ∧ x i-x' i = (m : ℤ)-1 := by
  classical
  let x (j : Fin m) : ℤ := 1 + if j = i then (m : ℤ)-1 else 0
  let x' : Fin m → ℤ := fun _ => 1
  have hx' : ∀ j, rounded m x' j = 1 := by
    intro j
    have ha : accumulated x' j = (m : ℤ)+1 := by
      simp [accumulated, x', add_comm]
    change awayRound ((accumulated x' j : ℚ)/(2*(m : ℚ))) = 1
    rw [ha, positive_interval m hm _ _ (by decide)]
    simp [lower]
    omega
  have hx : ∀ j, rounded m x j = 1 := by
    intro j
    have hsum : ∑ j, x j = 2*(m : ℤ)-1 := by
      simp [x, sum_add_distrib, sum_ite_eq']
      ring
    change awayRound ((accumulated x j : ℚ)/(2*(m : ℚ))) = 1
    rw [positive_interval m hm _ _ (by decide)]
    simp only [accumulated, hsum, x, lower, Int.zero_lt_one, ite_true, mul_one, add_zero,
      Nat.cast_mul, Nat.cast_ofNat]
    split <;> omega
  refine ⟨x,x',funext fun j => (hx j).trans (hx' j).symm,hx,?_,?_⟩
  · intro j hj
    simp [x,x',hj]
  · simp [x,x']

/-- Sharp variation at any prescribed coordinate over all equal rounded outputs.
Positive labels suffice for attainment. -/
theorem sharp_coordinate (m : ℕ) (hm : 2 ≤ m) (he : Even m) (i : Fin m) :
    (∀ x x' : Fin m → ℤ, rounded m x = rounded m x' →
      |x i-x' i| ≤ coordinateBound m) ∧
    ∃ x x' : Fin m → ℤ, rounded m x = rounded m x' ∧
      (∀ j, 0 < rounded m x j) ∧ x i-x' i = coordinateBound m :=
  ⟨fun _ _ h => coord_upper m hm h i, coord_attains m hm he i⟩

/-- Sharp variation if the inputs differ only at the prescribed coordinate.
The constant output one suffices, even when the dimension is odd. -/
theorem sharp_single_coordinate (m : ℕ) (hm : 0 < m) (i : Fin m) :
    (∀ x x' : Fin m → ℤ, rounded m x = rounded m x' →
      (∀ j, j ≠ i → x j = x' j) → |x i-x' i| ≤ (m : ℤ)-1) ∧
    ∃ x x' : Fin m → ℤ, rounded m x = rounded m x' ∧
      (∀ j, rounded m x j = 1) ∧
      (∀ j, j ≠ i → x j = x' j) ∧ x i-x' i = (m : ℤ)-1 :=
  ⟨fun _ _ h hoff => single_upper m hm h i hoff, single_attains m hm i⟩

end
end D5.S3.ArithSums.RoundedSumFiber
