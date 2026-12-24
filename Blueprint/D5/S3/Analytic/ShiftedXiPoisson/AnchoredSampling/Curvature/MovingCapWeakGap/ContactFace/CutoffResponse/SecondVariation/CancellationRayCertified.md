# The cutoff coefficient on the cancelling ray

## Abstract

The cutoff coefficient on the cancelling ray

**Theorem 1.1 (A strict interval for the quadratic coefficient on the cancelling ray).**

Lean statement: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Assume that the radial numerator vanishes at ρ and let k be the balanced contact depth. The contact curve W has W(0)=k and derivative s at zero. Let λ be the fixed slope that cancels the first-order volume coefficient. Then λ>s, and d=k+λt−W(t)>0 for sufficiently small positive t.

On the cancelling ray, let e be the line Hessian at cap capAt ρ (t,k+λt) and weight t⁵, and Q its infimum on the capped unit directions. The infimum is attained and all attaining pairs have the same depth. For each attaining pair take the normalized reference excess E on its scaled depth. There is a common radius R>0 such that E attains its minimum on [k−R,k+R]. Every minimizer m gives the same value E(m)/d²=b(t), for a function b common to all the attaining pairs.

The sample set takes depths in the unit depth triangle and angles measured from the attaining direction. It requires the line Hessian to be strictly less than Q+t²E(m)+t⁴d²ℓ. Each gate takes scaled depths and coordinates β with |tβ|<1. It tests the restored depth and the corresponding angle, arcsin(tβ) or π−arcsin(tβ), for membership in the sample set. Let V(ℓ) be the volume of the symmetric difference of these gates. Then V(ℓ)/(td³) has constant coefficient C₀ and quadratic coefficient B₀+16k√a ℓ/(G√H), with uniform error o(t²) for ℓ in any fixed bounded interval, all attaining pairs and all their face minima.

The zero-cutoff coefficient B₀ equals the reduced finite polar sum for the radial root ρ, balanced depth k, contact slope s and cancelling slope λ. It satisfies 95<B₀<96. Bracket the radial root and balanced depth, correct the stationary depths through cubic order, and enclose the normalized face value through quadratic order. At each of the four cosine nodes, evaluate both signs of the sine and both radial nodes. Propagate the rational intervals through the signed angular difference and its Jacobian, then apply the angular weights.

## References

- Truth anchor: `D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/CancellationRayCertified.cancellation_ray_certified`
- Dependency: [D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/SecondVariation/QuadraticCutoff](QuadraticCutoff.md)
