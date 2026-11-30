# Optimal winding with a cap on the two half-means

## Abstract

The fractional part of half the cap selects a minimum-cost winding in a two-leg wrapped gyroscope.

**Definition 1.1 (Admissible half-means).**

Lean statement: `D5/S3/Geometry/WrappedGyroscope/CappedWinding.Admissible`

*Formalization.* `D5/S3/Geometry/WrappedGyroscope/CappedWinding.Admissible` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Both half-means x and y are positive and at most A. The integer winding m satisfies 3y-x=4m.

**Theorem 1.2 (Attained minimum over all integer winding sectors).**

$$\forall A \in R,\; \forall f \in R \to R,\; \left(0 < A \land \operatorname{AntitoneOn}\left(f, \operatorname{Ioi}\left(0\right)\right)\right) \Rightarrow \left(\left(\frac{A}{2} - \operatorname{floor}\left(\frac{A}{2}\right) \le \frac{3}{4} \Rightarrow \operatorname{Admissible}\left(A, A, A - \operatorname{min}\left(\frac{4 \cdot \left(\frac{A}{2} - \operatorname{floor}\left(\frac{A}{2}\right)\right)}{3}, 4 \cdot \left(1 - \left(\frac{A}{2} - \operatorname{floor}\left(\frac{A}{2}\right)\right)\right)\right), \operatorname{floor}\left(\frac{A}{2}\right)\right)\right) \land \left(\left(\frac{3}{4} \le \frac{A}{2} - \operatorname{floor}\left(\frac{A}{2}\right) \Rightarrow \operatorname{Admissible}\left(A, A - \operatorname{min}\left(\frac{4 \cdot \left(\frac{A}{2} - \operatorname{floor}\left(\frac{A}{2}\right)\right)}{3}, 4 \cdot \left(1 - \left(\frac{A}{2} - \operatorname{floor}\left(\frac{A}{2}\right)\right)\right)\right), A, \operatorname{floor}\left(\frac{A}{2}\right) + 1\right)\right) \land \left(\forall x \in R,\; \forall y \in R,\; \forall m \in Z,\; \operatorname{Admissible}\left(A, x, y, m\right) \Rightarrow f\left(A\right) + f\left(A - \operatorname{min}\left(\frac{4 \cdot \left(\frac{A}{2} - \operatorname{floor}\left(\frac{A}{2}\right)\right)}{3}, 4 \cdot \left(1 - \left(\frac{A}{2} - \operatorname{floor}\left(\frac{A}{2}\right)\right)\right)\right)\right) \le f\left(x\right) + f\left(y\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/WrappedGyroscope/CappedWinding.capped_winding_optimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write k for the floor of A/2 and r for its fractional part. For m at most k, the winding equation and x at most A force y at most A-4r/3. For m at least k+1, the other cap instead forces x at most A-4(1-r). Every feasible pair therefore has one coordinate at most the better of the two smaller-coordinate bounds.

The winning pair has one coordinate at A. Below the switch it uses winding k, above the switch it uses winding k+1, and at r=3/4 both pairs qualify. Its smaller coordinate is positive because the lower-sector candidate is always positive. Applying the nonincreasing cost separately in the two coordinates gives the global minimum. A cost with a flat interval may admit additional minimizers.

For the S arc and outer semicircle, assume both travelers follow the same speed law at corresponding arclengths. With constant cruises on the two halves, the coordinate time is the half-length times the sum of the physical costs at the half-means. For a varying speed, convexity of the physical cost gives this expression as a Jensen lower bound. Attainment by smooth motion depends on the permitted start and stop controls. See Quantum Geometry, Section 38.18.2, for the transport and time derivations.

## References

- Truth anchor: `D5/S3/Geometry/WrappedGyroscope/CappedWinding.Admissible`
- Truth anchor: `D5/S3/Geometry/WrappedGyroscope/CappedWinding.capped_winding_optimum`
