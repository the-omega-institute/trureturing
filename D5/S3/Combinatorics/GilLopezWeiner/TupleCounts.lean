/- GID: D5/S3/Combinatorics/GilLopezWeiner/TupleCounts
   generality: I
   mirror-B: none(waiver:covered-by-gil-lopez-weiner-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Generating functions for primitive tuples and marked cores. -/

import D5.S3.Combinatorics.GilLopezWeiner.SuffixBridge
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.NatAntidiagonal
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset PowerSeries

namespace GilLopezWeiner

/-- An ordered tuple of primitive permutations with total added length d.
Each component of length i+1 adds i letters because its first endpoint is shared. -/
noncomputable def PrimitiveTuple : ℕ → ℕ → Type
  | 0, d => PLift (d = 0)
  | r + 1, d => Σ i : Fin (d + 1),
    {w // w ∈ separatedWords 1 1 (i.val + 1)} × PrimitiveTuple r (d - i.val)

noncomputable instance primitiveTupleFintype (r d : ℕ) : Fintype (PrimitiveTuple r d) := by
  induction r generalizing d with
  | zero => unfold PrimitiveTuple; infer_instance
  | succ r ih =>
    unfold PrimitiveTuple
    letI (i : Fin (d + 1)) := ih (d - i.val)
    infer_instance

theorem coeff_f_pow (r d : ℕ) :
    coeff d (f ^ r) = (Fintype.card (PrimitiveTuple r d) : ℤ) := by
  induction r generalizing d with
  | zero =>
    by_cases hd : d = 0
    · subst d
      rw [pow_zero, coeff_zero_one]
      let : Unique (PrimitiveTuple 0 0) := ⟨⟨⟨rfl⟩⟩, fun v => by cases v; rfl⟩
      rw [Fintype.card_unique, Nat.cast_one]
    · rw [pow_zero, coeff_one, ite_eq_right hd]
      let : IsEmpty (PrimitiveTuple 0 d) := ⟨fun v => hd v.down⟩
      simp
  | succ r ih =>
    rw [pow_succ', coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk (fun p => coeff p.1 f * coeff p.2 (f ^ r)),
      ← Fin.sum_univ_eq_sum_range]
    change _ = (Fintype.card (Σ i : Fin (d + 1),
      {w // w ∈ separatedWords 1 1 (i.val + 1)} × PrimitiveTuple r (d - i.val)) : ℤ)
    rw [Fintype.card_sigma, Nat.cast_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Fintype.card_prod, Nat.cast_mul, Fintype.card_coe, ih]
    simp [f, TCount]

/-- Marked positions in the ordered k-slot tuple. -/
abbrev MarkedPositions (k j : ℕ) :=
  {s // s ∈ (univ : Finset (Fin k)).powersetCard j}

theorem card_markedPositions (k j : ℕ) :
    Fintype.card (MarkedPositions k j) = k.choose j := by
  rw [Fintype.card_coe, card_powersetCard, card_univ, Fintype.card_fin]

/-- The finite sets used for all distances, including the singleton-base case. -/
noncomputable def countedWords (a k n : ℕ) : Finset (List ℕ) :=
  if k = 0 then
    if n = a then (avoidingWords (a - 1)).map ⟨List.cons a, fun _ _ h => (List.cons.inj h).2⟩ else ∅
  else separatedWords a k n

noncomputable def countedCores (a j n : ℕ) : Finset (List ℕ) :=
  if j = 0 then countedWords a 0 n else coreWords a j n

theorem card_countedWords (a k n : ℕ) : (countedWords a k n).card = TCount a k n := by
  by_cases hk : k = 0 <;> by_cases hn : n = a <;> simp [countedWords, TCount, hk, hn]

theorem card_countedCores (a j n : ℕ) : (countedCores a j n).card = HCount a j n := by
  by_cases hj : j = 0 <;> simp [countedCores, HCount, hj, card_countedWords]

/-- At total size n, select the number of marked slots, those positions,
the total length added by the unmarked primitives, those primitives in
order, and a core of the complementary size. -/
abbrev CoreAndUnmarked (a k n : ℕ) :=
  Σ j : Fin (k + 1), MarkedPositions k j.val ×
    (Σ d : Fin (n + 1), PrimitiveTuple (k - j.val) d.val ×
      {w // w ∈ countedCores a j.val (n - d.val)})

theorem coeff_weighted_core (a k n : ℕ) :
    coeff n (weightedBinomial f (H a) k) = (Fintype.card (CoreAndUnmarked a k n) : ℤ) := by
  unfold weightedBinomial
  rw [← sum_range_reflect (n := k + 1), map_sum]
  simp only [Nat.add_sub_cancel]
  rw [← Fin.sum_univ_eq_sum_range, Fintype.card_sigma, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro j _
  have hj : j.val ≤ k := Nat.le_of_lt_succ j.isLt
  rw [Nat.choose_symm hj, Nat.sub_sub_self hj, Fintype.card_prod,
    Nat.cast_mul, card_markedPositions, Fintype.card_sigma, Nat.cast_sum]
  rw [mul_assoc, coeff_natCast_mul]
  apply congrArg ((k.choose j.val : ℤ) * ·)
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk
    (fun p => coeff p.1 (f ^ (k - j.val)) * coeff p.2 (H a j.val)), ← Fin.sum_univ_eq_sum_range]
  apply Finset.sum_congr rfl
  intro d _
  rw [coeff_f_pow, H, coeff_mk, Fintype.card_prod, Fintype.card_coe, card_countedCores, Nat.cast_mul]

/-- A degree-preserving finite equivalence supplies the forward count
and hence the all-coefficients statement of Conjecture 1(i). -/
theorem conjectureOne_of_equiv
    (h : ∀ a k n, 1 ≤ a → (countedWords a k n : Type) ≃ CoreAndUnmarked a k n) :
    ConjectureOne := by
  apply conjectureOne_of_core_count
  intro a ha k
  apply PowerSeries.ext
  intro n
  rw [T, coeff_mk, coeff_weighted_core, ← Fintype.card_congr (h a k n ha),
    Fintype.card_coe, card_countedWords]


end GilLopezWeiner
