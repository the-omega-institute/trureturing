/- GID: D5/S3/Quantum/AURICOmega/RationalSpinor/WeightedStepNormDrift
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalSpinor/WeightedStepNormDrift
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: A weighted implicit quaternion step with a pure generator changes the squared norm by one minus twice the weight times the squared displacement. -/

module
prelude
public import OmegaMath.Calculus.MidpointDrift

/-! The change of the squared norm in one weighted implicit step of a rational quaternion.

The theorem applies a proof from `Omega.Calculus.MidpointDrift` of OmegaMath. A
`RationalQuaternion` is an integer quaternion with a positive integer denominator, of any norm. The
weight `p / (d + 1)` stands for an arbitrary rational number.
-/

namespace D5.S3.Quantum.AURICOmega.RationalSpinor.WeightedStepNormDrift

open Omega
open Omega.Calculus.MidpointDrift (RationalQuaternion AlphaStepEquation)

/-- Let the rational quaternion `a` have real part zero, let `α = p / (d + 1)`, and let `x₀`
and `x` be rational quaternions of any norm with `(1 + α a) x = (1 - (1 - α) a) x₀`. Then
`|x|² - |x₀|² = (1 - 2α) |x - x₀|²`. -/
public theorem weighted_step_norm_drift (p : Int) (d : Nat) (a x₀ x : RationalQuaternion)
    (pure : Eq a.num.w Int.zero) (step : AlphaStepEquation p d a x₀ x) :
    IntRatio.Equivalent (x.normSq.sub x₀.normSq)
      ((IntRatio.one.sub (IntRatio.two.mul (IntRatio.fraction p d))).mul (x.sub x₀).normSq) :=
  Omega.Calculus.MidpointDrift.alpha_sampling_norm_drift_of_equation p d a x₀ x pure step

end D5.S3.Quantum.AURICOmega.RationalSpinor.WeightedStepNormDrift
