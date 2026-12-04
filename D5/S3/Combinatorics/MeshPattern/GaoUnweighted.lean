/- GID: D5/S3/Combinatorics/MeshPattern/GaoUnweighted
   generality: I
   mirror-B: D5/B/S3/Combinatorics/MeshPattern/GaoUnweighted
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Specialize separable mesh distributions to the large Schroeder series. -/

/- Four-slot audit disposition: https://github.com/the-omega-institute/trureturing/issues/39907. -/

import D5.S3.Combinatorics.MeshPattern.GaoDistributions
import Mathlib.RingTheory.PowerSeries.Schroder

namespace GaoConcreteMarkingStates

open D5.S1.Words.Patterns.Separable.CutFactorization (Avoider)
open D5.S1.Words.Patterns.Separable.ActualCardinality (actual_schroder_cardinality)
open D5.S3.Combinatorics.MeshPattern.Class69InvolutionRefutation (IsOccurrence occ)
open scoped BigOperators

set_option autoImplicit false

private theorem occ_le_pair_count (R : Finset (ℕ × ℕ)) {n : ℕ} (π : Equiv.Perm (Fin n)) :
    occ R π ≤ n * n := by
  let : DecidablePred (fun p : Fin n × Fin n => IsOccurrence R π p.1 p.2) :=
    fun p => by
      unfold IsOccurrence
      infer_instance
  unfold occ
  exact (Finset.card_filter_le _ _).trans_eq (by simp)

/-- Setting the occurrence variable to one recovers the positive-size avoider counts. -/
theorem unweighted_coefficient (R : Finset (ℕ × ℕ)) (n : ℕ) :
    ∑ k ∈ Finset.range (n * n + 1), gaoCoefficient R n k =
      if n = 0 then 0 else Nat.largeSchroder (n - 1) := by
  classical
  by_cases zero : n = 0
  · simp [zero]
  rw [ite_eq_right zero, ← actual_schroder_cardinality.2.1 n (Nat.pos_of_ne_zero zero)]
  let : Fintype (Avoider n) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, ← Finset.card_univ]
  rw [Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Avoider n))) (f := fun π => occ R π.val)
    (t := Finset.range (n * n + 1))
    (fun π _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (occ_le_pair_count R π.val)))]
  apply Finset.sum_congr rfl
  intro k _
  rw [gaoCoefficient_eq_card R (Nat.pos_of_ne_zero zero), Nat.card_eq_fintype_card]
  exact Fintype.card_subtype _

/-- The unweighted positive-size series has zero constant term. -/
def unweightedSeries (R : Finset (ℕ × ℕ)) : PowerSeries ℤ :=
  PowerSeries.mk fun n => (∑ k ∈ Finset.range (n * n + 1), gaoCoefficient R n k : ℕ)

theorem unweighted_quadratic (R : Finset (ℕ × ℕ)) :
    unweightedSeries R ^ 2 + (PowerSeries.X - 1) * unweightedSeries R + PowerSeries.X = 0 := by
  have identity : unweightedSeries R =
      PowerSeries.X * PowerSeries.largeSchroderSeries.map (Nat.castRingHom ℤ) := by
    ext n
    rcases n with _ | n
    · simp [unweightedSeries, PowerSeries.coeff_zero_eq_constantCoeff]
    · simp [unweightedSeries, PowerSeries.coeff_succ_X_mul, unweighted_coefficient]
  have equation := congrArg (PowerSeries.map (Nat.castRingHom ℤ))
    PowerSeries.largeSchroderSeries_eq_one_add_X_mul_largeSchroderSeries_add_X_mul_largeSchroderSeries_sq
  simp only [map_add, map_one, map_mul, PowerSeries.map_X, map_pow] at equation
  rw [identity]
  linear_combination -(PowerSeries.X : PowerSeries ℤ) * equation

end GaoConcreteMarkingStates
