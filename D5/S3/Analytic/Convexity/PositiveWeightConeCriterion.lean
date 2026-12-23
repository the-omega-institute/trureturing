/- GID: D5/S3/Analytic/Convexity/PositiveWeightConeCriterion
   generality: G
   mirror-B: D5/B/S3/Analytic/Convexity/PositiveWeightConeCriterion
   mirror-E: none(waiver:kernel-checked-weighted-cone-criterion)
   anchors: []
   utility: none
   digest: Coordinate lifts and one strict lift characterize all positive weights. -/

import D5.S3.Analytic.Convexity.FarkasAlternative
import Mathlib.Tactic

/-! Omega original. A finite criterion for strict feasibility throughout a positive weight cone. -/

open scoped BigOperators Matrix

set_option autoImplicit false

namespace D5.S3.Analytic.Convexity.PositiveWeightConeCriterion

variable {I J K F : Type*} [Fintype J] [Fintype K]
  [Field F] [LinearOrder F] [IsStrictOrderedRing F]

open D5.S3.Analytic.Convexity.FarkasAlternative (equality_farkas)

omit [LinearOrder F] [IsStrictOrderedRing F] in
private theorem mulVec_weighted_sum (A : Matrix I J F) (a : K → F) (z : K → J → F) :
    A *ᵥ (∑ k, a k • z k) = ∑ k, a k • (A *ᵥ z k) := by
  simp only [← Matrix.mulVecLin_apply, map_sum, map_smul]

/-- Feasibility with strictly positive coefficients throughout the positive parameter cone is
equivalent to a strictly positive lift of the sum and nonnegative lifts of the individual
generators. The strict lift contributes with the minimum input weight at every parameter. -/
theorem forall_pos_lift_iff [Finite I] [Nonempty K] (A : Matrix I J F) (v : K → I → F) :
    (∀ a : K → F, (∀ k, 0 < a k) →
      ∃ z : J → F, (∀ j, 0 < z j) ∧ A *ᵥ z = ∑ k, a k • v k) ↔
    (∃ z : J → F, (∀ j, 0 < z j) ∧ A *ᵥ z = ∑ k, v k) ∧
      ∀ k, ∃ z : J → F, 0 ≤ z ∧ A *ᵥ z = v k := by
  classical
  letI := Fintype.ofFinite I
  constructor
  · intro hall
    refine ⟨?_, ?_⟩
    · simpa only [one_smul] using hall (fun _ ↦ 1) (fun _ ↦ zero_lt_one)
    · intro k
      by_contra h
      have hseparator : ∃ y : I → F, 0 ≤ Aᵀ *ᵥ y ∧ v k ⬝ᵥ y < 0 := by
        by_contra hnone
        exact equality_farkas A (v k) (propext (iff_of_false h hnone))
      obtain ⟨y, hy, hyneg⟩ := hseparator
      let r := (∑ i, v i) ⬝ᵥ y
      let c := v k ⬝ᵥ y
      have hc : c < 0 := hyneg
      let t := (|r| + 1) / (-c)
      have ht : 0 < t := div_pos (by positivity) (neg_pos.mpr hc)
      let a : K → F := fun i ↦ 1 + if i = k then t else 0
      have hapos (i : K) : 0 < a i := by
        dsimp [a]
        split <;> linarith
      obtain ⟨z, hz, hAz⟩ := hall a hapos
      have hsum : (∑ i, a i • v i) = (∑ i, v i) + t • v k := by
        simp [a, add_smul, Finset.sum_add_distrib, ite_smul]
      have hnonneg : 0 ≤ (A *ᵥ z) ⬝ᵥ y := by
        rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec A]
        exact dotProduct_nonneg_of_nonneg (fun j ↦ (hz j).le) hy
      have hprod : t * c = -(|r| + 1) := by
        have htprod : t * (-c) = |r| + 1 :=
          div_mul_cancel₀ (|r| + 1) (ne_of_gt (neg_pos.mpr hc))
        rw [mul_neg] at htprod
        linarith only [htprod]
      rw [hAz, hsum, add_dotProduct, smul_dotProduct] at hnonneg
      change 0 ≤ r + t * c at hnonneg
      rw [hprod] at hnonneg
      linarith only [hnonneg, le_abs_self r]
  · rintro ⟨⟨z0, hz0, hAz0⟩, hrays⟩ a ha
    choose z hz hAz using hrays
    let m := Finset.univ.inf' Finset.univ_nonempty a
    have hm : 0 < m := (Finset.lt_inf'_iff _).mpr (fun k _ ↦ ha k)
    have hma (k : K) : m ≤ a k := Finset.inf'_le a (Finset.mem_univ k)
    refine ⟨m • z0 + ∑ k, (a k - m) • z k, ?_, ?_⟩
    · intro j
      simp only [Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact add_pos_of_pos_of_nonneg (mul_pos hm (hz0 j))
        (Finset.sum_nonneg (fun k _ ↦ mul_nonneg (sub_nonneg.mpr (hma k)) (hz k j)))
    · rw [Matrix.mulVec_add, Matrix.mulVec_smul, mulVec_weighted_sum, hAz0]
      simp_rw [hAz, Finset.smul_sum, ← Finset.sum_add_distrib, ← add_smul]
      simp

end D5.S3.Analytic.Convexity.PositiveWeightConeCriterion
