/- GID: D5/S3/Geometry/Distances/KhandhawitEighthPower/SphericalFourDesign
   generality: G
   mirror-B: D5/B/S3/Geometry/Distances/KhandhawitEighthPower/SphericalFourDesign
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The off-center bound and tight spherical four-design rigidity for eighth-power potentials. -/

import D5.S3.Geometry.Distances.KhandhawitEighthPower.SphereRigidity
import D5.S3.Geometry.Distances.KhandhawitEighthPower.ZonalDesign
import D5.S3.Geometry.SphericalDesigns.RoundMoments

namespace D5.S3.Geometry.Distances.KhandhawitEighthPower.SphericalFourDesign

open Pairing SphereRigidity ZonalDesign
open D5.S3.Geometry.SphericalDesigns.PolynomialMoments
open D5.S3.Geometry.SphericalDesigns.RoundMoments
open MeasureTheory
open scoped BigOperators RealInnerProductSpace

/-- Khandhawit, arXiv:2612.17520v1, Conjecture 4.3 at `p = 4`.
The off-center bound counts indices with multiplicity. At equality in the total count, the
points lie on a concentric sphere of positive radius and their distinct unit directions form
a tight spherical four-design. -/
theorem eighth_power_spherical_four_design {d N : ℕ} (hd : 2 ≤ d)
    (a : Fin N → EuclideanSpace ℝ (Fin d)) (center : EuclideanSpace ℝ (Fin d))
    {radius : ℝ} (hRadius : 0 < radius)
    (hconst : ∃ k : ℝ, ∀ x : EuclideanSpace ℝ (Fin d), ‖x - center‖ = radius →
      (∑ i, ‖x - a i‖ ^ 8) = k)
    (hoff : ∃ i, a i ≠ center) :
    (d : ℝ) * ((d : ℝ) + 3) / 2 ≤
        ((Finset.univ.filter (fun i => a i ≠ center)).card : ℝ) ∧
      ((N : ℝ) = (d : ℝ) * ((d : ℝ) + 3) / 2 →
        ∃ R > 0, ∃ ξ : Fin N → EuclideanSpace ℝ (Fin d),
          ∃ hunit : ∀ i, ‖ξ i‖ = 1,
            (∀ i, ‖a i - center‖ = R) ∧
            (∀ i, a i - center = R • ξ i) ∧ Function.Injective ξ ∧
            (∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ = 1 →
              UnweightedZonalMoments (d : ℝ) Finset.univ (fun i => ⟪ξ i, x⟫)) ∧
            (directions ξ hunit).card = N ∧
            ∀ (p : MvPolynomial (Fin d) ℝ), p.totalDegree ≤ 4 →
              empiricalAverage (directions ξ hunit)
                  (fun x => MvPolynomial.eval (fun i => (x : EuclideanSpace ℝ (Fin d)) i) p) =
                ∫ x : UnitSphere (Fin d),
                  MvPolynomial.eval (fun i => (x : EuclideanSpace ℝ (Fin d)) i) p
                    ∂roundMeasure (Fin d)) := by
  obtain ⟨hbound, hequality⟩ := eighth_power_sphere_rigidity hd a center hRadius hconst hoff
  refine ⟨hbound, ?_⟩
  intro hN
  obtain ⟨R, hR, ξ, hcommon, hunit, hpolar, hinj, hzonal⟩ := hequality hN
  have hNpos : 0 < N := by
    exact_mod_cast (show (0 : ℝ) < (N : ℝ) by
      rw [hN]
      have hdpos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
      positivity)
  let : Nonempty (Fin d) := ⟨⟨0, by omega⟩⟩
  refine ⟨R, hR, ξ, hunit, hcommon, hpolar, hinj, hzonal, ?_⟩
  apply polynomial_average_eq_of_zonal_moments hd hNpos ξ hunit hinj hzonal
  intro u
  simpa only [Fintype.card_fin] using round_directional_moments_four u

end D5.S3.Geometry.Distances.KhandhawitEighthPower.SphericalFourDesign
