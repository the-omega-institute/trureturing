/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/NonlinearCoverIncidenceEnergy
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/NonlinearCoverIncidenceEnergy
   mirror-E: none(waiver:nonlinear-owner-incidence-energy)
   anchors: []
   utility: none
   digest: Actual owner-incidence weighted nonlinear fixed-point observation error energy. -/

import D5.S3.Geometry.Hyperideal.PhysicalCap.NonlinearCoverLocality
import D5.S3.Geometry.Hyperideal.ProjectiveVolume.FiniteCoverLocality
import Mathlib.Tactic.Ring

open Function
open scoped BigOperators
namespace D5.S3.Geometry.Hyperideal.PhysicalCap.NonlinearCoverIncidenceEnergy
open D5.S3.Geometry.Hyperideal.ProjectiveVolume.FiniteCoverLocality
  (away deg incidence_weighted_square)
open D5.S3.Geometry.Hyperideal.PhysicalCap.NonlinearCoverLocality (nonlinear_locality)

variable {X E O Y : Type*} [MetricSpace X] [MetricSpace Y]
  [Fintype E] [DecidableEq E] [Fintype O]

/-- On the actual owner-incidence interface, the squared observation
error summed over occurrences is bounded by the degree-weighted
exponential profile of the possibly nonuniform separation depths.
This combines the abstract nonlinear theorem with the frozen actual
away predicate and its exact occurrence-to-owner square identity. -/
theorem occurrence_energy_locality (owner : O → E)
    (f g : X → X) (q : NNReal) (hf : ContractingWith q f)
    (obs : X → E → Y) (hobs : ∀ u v i, dist (obs u i) (obs v i) ≤ dist u v)
    (R : E → E → Prop) (S : Set E)
    (hlocal : ∀ u v i, i∉S → (∀ j, R i j → obs u j = obs v j) →
      obs (f u) i = obs (g v) i)
    (B : ℝ) (hfg : ∀ z, dist (f z) (g z) ≤ B)
    (x y : X) (hx : IsFixedPt f x) (hy : IsFixedPt g y)
    (depth : E → Nat) (hdepth : ∀ e, away R S (depth e) e) :
    (∑ o, (dist (obs x (owner o)) (obs y (owner o)))^2) ≤
      (B/(1-(q:ℝ)))^2 * ∑ e, (deg owner e:ℝ)*(q:ℝ)^(2*depth e) := by
  have hA : ∀ k i, away R S (k+1) i → i∉S ∧ ∀ j, R i j → away R S k j := by
    intro k i hi
    exact hi
  have hpoint : ∀ e, dist (obs x e) (obs y e) ≤
      (q:ℝ)^(depth e)*(B/(1-(q:ℝ))) := fun e =>
    nonlinear_locality f g q hf obs hobs R S (away R S) hA hlocal
      B hfg x y hx hy (depth e) e (hdepth e)
  rw [incidence_weighted_square owner (fun e => dist (obs x e) (obs y e))]
  calc
    _ ≤ ∑ e, (deg owner e:ℝ) *
        ((q:ℝ)^(depth e)*(B/(1-(q:ℝ))))^2 := by
      apply Finset.sum_le_sum
      intro e _
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ dist_nonneg (hpoint e) 2) (by positivity)
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro e _
      rw [mul_pow, mul_comm 2 (depth e), pow_mul]
      ring

#print axioms occurrence_energy_locality
end D5.S3.Geometry.Hyperideal.PhysicalCap.NonlinearCoverIncidenceEnergy
