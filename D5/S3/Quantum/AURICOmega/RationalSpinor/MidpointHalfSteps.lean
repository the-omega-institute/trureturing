/- GID: D5/S3/Quantum/AURICOmega/RationalSpinor/MidpointHalfSteps
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/RationalSpinor/MidpointHalfSteps
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The squared-norm ratio of a weighted implicit quaternion step with a pure generator, and the projective and signed fidelities of both halves of a midpoint step. -/

module
prelude
public import OmegaMath.Calculus.MidpointDrift.Kernels

/-! Exact norm ratio and fidelities of implicit steps of rational quaternions.

A `RationalQuaternion` is an integer quaternion with a positive integer denominator, of any norm.
The weight `p / (d + 1)` stands for an arbitrary rational number `α`, and `AlphaStepEquation` is the
equation `(1 + α a) x = (1 - (1 - α) a) x₀` after clearing denominators. `CayleyStepEquation σ x₀ x`
is its case with weight one half and generator `a = -2σ`, that is `(1 - σ) x = (1 + σ) x₀`. The full
step from `x₀` ends at `[x, x₀, x] = x x̄₀ x`.

The theorems apply proofs from `Omega.Calculus.MidpointDrift` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Quantum.AURICOmega.RationalSpinor.MidpointHalfSteps

open Omega
open Omega.Calculus.MidpointDrift (RationalQuaternion AlphaStepEquation CayleyStepEquation
  signedFidelity fullStep)

/-- Let `a` have real part zero, let `α = p / (d + 1)`, and let `(1 + α a) x = (1 - (1 - α) a) x₀`.
Then `|x|² = (1 + (1 - α)² |a|²) / (1 + α² |a|²) · |x₀|²`, for a start `x₀` of any norm. -/
theorem weighted_step_norm_ratio (p : Omega.Int) (d : Omega.Nat) (a x₀ x : RationalQuaternion)
    (pure : Omega.Eq a.num.w Omega.Int.zero) (step : AlphaStepEquation p d a x₀ x) :
    let α := IntRatio.fraction p d
    let β := IntRatio.one.sub α
    IntRatio.Equivalent x.normSq
      (((IntRatio.one.add ((β.mul β).mul a.normSq)).mul
        (IntRatio.one.add ((α.mul α).mul a.normSq)).inv).mul x₀.normSq) :=
  Omega.Calculus.MidpointDrift.step_normSq_ratio p d a x₀ x pure step

/-- Let `σ` have real part zero, let `x₀` be nonzero, and let `(1 - σ) x = (1 + σ) x₀`. Then the
projective fidelity of `x₀` and `x` and that of `x` and `x x̄₀ x` are both
`((1 - |σ|²) / (1 + |σ|²))²`. -/
theorem midpoint_projective_half_steps (σ x₀ x : RationalQuaternion)
    (pure : Omega.Eq σ.num.w Omega.Int.zero) (nonzero : x₀.num.Nonzero)
    (step : CayleyStepEquation σ x₀ x) :
    let k := (IntRatio.one.sub σ.normSq).mul (IntRatio.one.add σ.normSq).inv
    Omega.And (IntRatio.Equivalent (Ternion.kappa x₀.num x.num) (k.mul k))
      (IntRatio.Equivalent (Ternion.kappa x.num (Ternion.triad x.num x₀.num x.num))
        (k.mul k)) :=
  Omega.Calculus.MidpointDrift.midpoint_projective_kernel σ x₀ x pure nonzero step

/-- Let `σ` have real part zero, let `|x₀| = 1`, and let `(1 - σ) x = (1 + σ) x₀`. Then the signed
fidelity `(1 + ⟨u, v⟩) / 2` of `x₀` and `x` and that of `x` and `x x̄₀ x` are both
`1 / (1 + |σ|²)`. -/
theorem midpoint_signed_half_steps (σ x₀ x : RationalQuaternion)
    (pure : Omega.Eq σ.num.w Omega.Int.zero) (unit : x₀.IsUnit)
    (step : CayleyStepEquation σ x₀ x) :
    let k := (IntRatio.one.add σ.normSq).inv
    Omega.And (IntRatio.Equivalent (signedFidelity x₀ x) k)
      (IntRatio.Equivalent (signedFidelity x (fullStep x₀ x)) k) :=
  Omega.Calculus.MidpointDrift.midpoint_signed_kernel σ x₀ x pure unit step

end D5.S3.Quantum.AURICOmega.RationalSpinor.MidpointHalfSteps
