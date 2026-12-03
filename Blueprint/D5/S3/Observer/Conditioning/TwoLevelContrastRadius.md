# Moving two target levels around their midpoint

## Abstract

How does angular fitting error change when the separation of two target levels moves?

At each retained address the role is zero or one. The target is the corresponding multiple of the contrast c on the unit circle. A trial t adds a free common origin to an address-dependent shape. Write E(t) for the largest retained circle distance, taking zero on an empty menu. For a new real contrast d, write U(t,d) for the same trial with its origin translated by (d−c)/2. A protocol P fixes the role table and the permitted pairs of shape and retained menu. Write H(P) if P admits a zero shape and every feasible radius at half-turn contrast is at least one quarter. Write L(P,d,r) if r is the attained least feasible radius at contrast d.

**Theorem 1.1 (Half the contrast displacement suffices).**

$$\forall t,d, E(U(t,d)) \le E(t) + \lvert d-c\rvert/2 \land (\forall P, H(P) \land 0 \le d \le 1/2 \implies L(P,d,d/2))$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/TwoLevelContrastRadius.two_level_fit_radius` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

After the common half-shift, a zero-role target moves relative to the prediction by half the contrast change. A one-role target moves by the same amount with the opposite sign. The circle distance is bounded by the absolute real displacement, even when the chosen lifts cross the circle seam. The triangle inequality and a maximum over the same retained menu give the first bound.

To fit contrast d between zero and half a turn, use an allowed zero shape with origin d/2. Its two target errors are bounded by d/2. Conversely, move any fit at d to half-turn contrast. If its original radius is e, the antipodal obstruction gives one quarter at most e+(1/2−d)/2. Rearrangement forces e to be at least d/2. The witnessed constant fit establishes attainment for arbitrary allowed families of shapes and masks.

For two independent reports with the same angular error bound, a discrepancy between their predictions can be hidden if their error arcs meet. In a model to which the antipodal quarter-turn discrepancy obstruction applies, the critical single-report half-width is then d/4. The protocol supplies its separate antipodal hypothesis.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/TwoLevelContrastRadius.two_level_fit_radius`
