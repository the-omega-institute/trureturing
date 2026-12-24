/- GID: D5/S3/Geometry/Distances/KhandhawitEighthPower/ZonalDesign
   generality: G
   mirror-B: D5/B/S3/Geometry/Distances/KhandhawitEighthPower/ZonalDesign
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Zonal moments give polynomial design averaging given the round moments. -/

import D5.S3.Geometry.Distances.KhandhawitEighthPower.Pairing
import D5.S3.Geometry.SphericalDesigns.PolynomialMoments

/-! From unweighted zonal equations to polynomial averages on the unit sphere. -/

namespace D5.S3.Geometry.Distances.KhandhawitEighthPower.ZonalDesign

open ScalarKernel Pairing
open D5.S3.Geometry.SphericalDesigns.PolynomialMoments
open MeasureTheory
open scoped BigOperators RealInnerProductSpace

noncomputable section

/-- The finite set of directions of a unit-vector family. -/
def directions {d N : ℕ} (ξ : Fin N → EuclideanSpace ℝ (Fin d))
    (hunit : ∀ i, ‖ξ i‖ = 1) : Finset (UnitSphere (Fin d)) := by
  classical
  exact Finset.univ.image (fun i =>
    ⟨ξ i, by simpa [Metric.mem_sphere, dist_zero_right] using hunit i⟩)

/-- The four unweighted zonal identities, for every unit test direction, give the
full degree-four polynomial averaging identity once the four directional moments
of normalized round measure are supplied. The directions are distinct, so the
averaging is over the finite set with the same cardinality as the indexed family. -/
theorem polynomial_average_eq_of_zonal_moments {d N : ℕ} (hd : 2 ≤ d) (hN : 0 < N)
    (ξ : Fin N → EuclideanSpace ℝ (Fin d)) (hunit : ∀ i, ‖ξ i‖ = 1)
    (hinj : Function.Injective ξ)
    (hzonal : ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 →
      UnweightedZonalMoments (d : ℝ) Finset.univ (fun i => ⟪ξ i, x⟫))
    (hround : ∀ u : EuclideanSpace ℝ (Fin d),
      (∫ x : UnitSphere (Fin d), ⟪u, (x : EuclideanSpace ℝ (Fin d))⟫ ∂roundMeasure (Fin d)) = 0 ∧
      (∫ x : UnitSphere (Fin d), ⟪u, (x : EuclideanSpace ℝ (Fin d))⟫ ^ 2
        ∂roundMeasure (Fin d)) = ‖u‖ ^ 2 / (d : ℝ) ∧
      (∫ x : UnitSphere (Fin d), ⟪u, (x : EuclideanSpace ℝ (Fin d))⟫ ^ 3
        ∂roundMeasure (Fin d)) = 0 ∧
      (∫ x : UnitSphere (Fin d), ⟪u, (x : EuclideanSpace ℝ (Fin d))⟫ ^ 4
        ∂roundMeasure (Fin d)) = 3 * ‖u‖ ^ 4 / ((d : ℝ) * ((d : ℝ) + 2)))
    : (directions ξ hunit).card = N ∧
      ∀ (p : MvPolynomial (Fin d) ℝ), p.totalDegree ≤ 4 →
        empiricalAverage (directions ξ hunit)
            (fun x => MvPolynomial.eval (fun i => (x : EuclideanSpace ℝ (Fin d)) i) p) =
          ∫ x : UnitSphere (Fin d), MvPolynomial.eval (fun i => (x : EuclideanSpace ℝ (Fin d)) i) p
            ∂roundMeasure (Fin d) := by
  classical
  let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  let : IsProbabilityMeasure (roundMeasure (Fin d)) := roundMeasure_isProbabilityMeasure
  let e (i : Fin N) : UnitSphere (Fin d) :=
    ⟨ξ i, by simpa [Metric.mem_sphere, dist_zero_right] using hunit i⟩
  have he : Function.Injective e := fun i j h => hinj (congrArg Subtype.val h)
  have hdirections : directions ξ hunit = Finset.univ.image e := rfl
  have hcard : (directions ξ hunit).card = N := by
    rw [hdirections, Finset.card_image_of_injective _ he, Finset.card_univ, Fintype.card_fin]
  have hNreal : (N : ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hdreal : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
  have hd2 : (d : ℝ) + 2 ≠ 0 := by positivity
  have hd4 : (d : ℝ) + 4 ≠ 0 := by positivity
  have havg (u : EuclideanSpace ℝ (Fin d)) (k : ℕ) :
      empiricalAverage (directions ξ hunit)
          (fun x => ⟪u, (x : EuclideanSpace ℝ (Fin d))⟫ ^ k) =
        (N : ℝ)⁻¹ * ∑ i, ⟪ξ i, u⟫ ^ k := by
    unfold empiricalAverage
    rw [hcard, hdirections, Finset.sum_image (fun _ _ _ _ h => he h)]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [real_inner_comm]
  have hpow (u : EuclideanSpace ℝ (Fin d)) (hu : ‖u‖ = 1) :
      (∑ i, ⟪ξ i, u⟫) = 0 ∧
      (∑ i, ⟪ξ i, u⟫ ^ 2) = (N : ℝ) / (d : ℝ) ∧
      (∑ i, ⟪ξ i, u⟫ ^ 3) = 0 ∧
      (∑ i, ⟪ξ i, u⟫ ^ 4) = 3 * (N : ℝ) / ((d : ℝ) * ((d : ℝ) + 2)) := by
    obtain ⟨h1, h2, h3, h4⟩ := hzonal u hu
    simp only [H1, H2, H3, H4, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h1 h2 h3 h4
    have scaleSum (a b : ℝ) (f : Fin N → ℝ) :
        (∑ i, a * f i / b) = a * (∑ i, f i) / b := by
      simp only [div_eq_mul_inv, Finset.sum_mul, Finset.mul_sum]
    rw [scaleSum] at h3 h4
    have h2' : (∑ i, ⟪ξ i, u⟫ ^ 2) = (N : ℝ) / (d : ℝ) := by
      simpa [div_eq_mul_inv] using sub_eq_zero.mp h2
    refine ⟨h1, h2', ?_, ?_⟩
    · simpa [h1] using h3
    · rw [h2'] at h4
      have heq : (∑ i, ⟪ξ i, u⟫ ^ 4) =
          6 * ((N : ℝ) / (d : ℝ)) / ((d : ℝ) + 4) -
            (N : ℝ) * (3 / (((d : ℝ) + 2) * ((d : ℝ) + 4))) := by
        linear_combination h4
      rw [heq]
      field_simp <;> ring
  have hsum (u : EuclideanSpace ℝ (Fin d)) (k : ℕ) (hk : k ≤ 4) :
      (N : ℝ)⁻¹ * ∑ i, ⟪ξ i, u⟫ ^ k =
        ∫ x : UnitSphere (Fin d), ⟪u, (x : EuclideanSpace ℝ (Fin d))⟫ ^ k
          ∂roundMeasure (Fin d) := by
    by_cases hu : u = 0
    · subst u
      simp [hNreal]
    · let v := ‖u‖⁻¹ • u
      have hnorm : ‖u‖ ≠ 0 := norm_ne_zero_iff.mpr hu
      have hv : ‖v‖ = 1 := by
        rw [show v = ‖u‖⁻¹ • u from rfl, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hnorm]
      have huv : u = ‖u‖ • v := by
        rw [show v = ‖u‖⁻¹ • u from rfl, smul_smul, mul_inv_cancel₀ hnorm, one_smul]
      have hscale (k : ℕ) : (∑ i, ⟪ξ i, u⟫ ^ k) =
          ‖u‖ ^ k * ∑ i, ⟪ξ i, v⟫ ^ k := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro i _
        conv_lhs => rw [huv]
        rw [real_inner_smul_right, mul_pow]
      obtain ⟨h1, h2, h3, h4⟩ := hpow v hv
      obtain ⟨h1r, h2r, h3r, h4r⟩ := hround u
      interval_cases k
      · simp [hNreal]
      · rw [hscale]
        simp [h1, h1r]
      · rw [hscale, h2, h2r]
        field_simp
      · rw [hscale, h3, mul_zero, mul_zero, h3r]
      · rw [hscale, h4, h4r]
        field_simp
  refine ⟨hcard, ?_⟩
  intro p hp
  apply polynomial_average_eq_of_moments_four _ ?_ p hp
  intro u k hk
  rw [havg]
  exact hsum u k hk

end

end D5.S3.Geometry.Distances.KhandhawitEighthPower.ZonalDesign
