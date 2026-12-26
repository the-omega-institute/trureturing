# Norm drift of a weighted implicit step

## Abstract

A weighted implicit quaternion step with a pure generator changes the squared norm by one minus twice the weight times the squared displacement.

Quaternions here have rational coordinates, written with an integer numerator and a common positive denominator. The generator a has real part zero. The weight is c = p/(d + 1) with an integer p and a natural number d, so it is an arbitrary rational number. The equation of the step is stated after clearing denominators, and rational numbers are compared by cross multiplication.

The mathematics belongs to OmegaMath, and the theorem below applies its proof. The theorem D5/S3/Quantum/AURICOmega/OmegaSphericalHaarMidpoint.alpha_sampling_norm_drift is the case of a start of norm one and the explicit step. It is a case of the theorem here because the explicit step satisfies the equation, which is Omega.Calculus.MidpointDrift.alpha_step_equation.

**Theorem 1.1 (The drift is one minus twice the weight times the squared displacement).**

$$\forall c \in \mathbb{Q},\; \forall a \in RationalQuaternions, y \in RationalQuaternions, x \in RationalQuaternions,\; \left(\operatorname{re}\left(a\right) = 0 \land {(1 + c \cdot a)} \cdot x = {(1 - {(1 - c)} \cdot a)} \cdot y\right) \Rightarrow \left|x\right|^{2} - \left|y\right|^{2} = {(1 - 2 \cdot c)} \cdot \left|x - y\right|^{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/RationalSpinor/WeightedStepNormDrift.weighted_step_norm_drift` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The start is written y and the end x. The start may have any norm, including zero, and x is any solution of the equation.

This is Omega.Calculus.MidpointDrift.alpha_sampling_norm_drift_of_equation. The equation says that x - y is the negative of a times the weighted mean (1 - c) y + c x. Left multiplication by a quaternion of real part zero gives a vector orthogonal to the factor, so x - y is orthogonal to that mean, and expanding the squared norms gives the identity.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/RationalSpinor/WeightedStepNormDrift.weighted_step_norm_drift`
