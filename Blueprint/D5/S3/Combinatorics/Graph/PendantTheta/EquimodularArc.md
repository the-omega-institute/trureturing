# An equimodular arc for pendant theta graphs

## Abstract

An explicit arc of the pendant theta equimodular locus lies in the upper half-plane outside the shifted unit circle.

**Definition 1.1 (The interval parametrization).**

$$\forall (s: [0, \frac{1}{2}]), \operatorname{equimodularArc}\left(s\right) = (s - 1) + i \sqrt{2 - s^{2} + \sqrt{5 - 4 s}}$$

*Formalization.* `D5/S3/Combinatorics/Graph/PendantTheta/EquimodularArc.equimodularArc` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The domain of equimodularArc is the closed real interval as a subtype and its codomain is the complex plane. In the coordinate formula, s denotes the underlying real value.

**Theorem 1.2 (Continuity, injectivity, and location).**

$$\begin{aligned}\operatorname{Continuous}\left(\operatorname{equimodularArc}\right) \land \operatorname{Injective}\left(\operatorname{equimodularArc}\right) \land\\(\forall (s: [0, \frac{1}{2}]), \left\lVert 1 + \operatorname{equimodularArc}\left(s\right) \right\rVert^{2} = \left\lVert 1 + 2 \operatorname{equimodularArc}\left(s\right) \right\rVert \land 0 < \operatorname{Im}\left(\operatorname{equimodularArc}\left(s\right)\right) \land 1 < \left\lVert 1 + \operatorname{equimodularArc}\left(s\right) \right\rVert) \land\\(\exists (s: [0, \frac{1}{2}]), (s: \mathbb{R}) \in (0, \frac{1}{2}))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PendantTheta/EquimodularArc.equimodular_arc_spec` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both radicands are positive throughout the interval. The real and imaginary coordinates are continuous, and the real coordinate s minus one determines the parameter. Writing r for the inner square root, the squared norm of one plus the arc point is 2 + r. The identity that r squared equals 5 minus 4 times s makes the squared norm of one plus twice the arc point equal to the square of 2 + r. Taking the nonnegative square root gives the stated equimodular equality.

The outer square root gives a strictly positive imaginary part, and 2 + r places the point strictly outside the unit circle centered at minus one. The parameter one quarter witnesses the open-interval clause. The arc supplies the geometric part of the pendant theta limit-set argument.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/PendantTheta/EquimodularArc.equimodularArc`
- Truth anchor: `D5/S3/Combinatorics/Graph/PendantTheta/EquimodularArc.equimodular_arc_spec`
