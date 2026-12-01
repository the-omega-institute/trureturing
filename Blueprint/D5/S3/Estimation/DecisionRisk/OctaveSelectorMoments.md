# The feasible region for erased-height clock moments

## Abstract

A selector on a half octave allocates one quarter of Lebesgue mass. Fixing its second-degree moment confines the fourth-degree moment to an explicit interval. Both endpoints are attained.

**Theorem 1.1 (A sharp pair of moment coordinates).**

$$L(q) \le z \le 1-L(1-q)$$

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/OctaveSelectorMoments.octave_selector_moments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let x range from 1/2 to 1 with Lebesgue measure. A selector t is almost everywhere strongly measurable on this interval and satisfies 0 ≤ t ≤ 1 almost everywhere. Write Mₙ(t) for the integral of xⁿt(x). Require M₀(t)=1/4 and express the other two coordinates as M₂(t)=(7/24)q and M₄(t)=(31/160)z. The factors are the integrals of x² and x⁴ over the full octave. In the height-erased clock model, q and z describe the fourth and sixth clock moments after the second has been matched.

Such a selector exists exactly when 19/56 ≤ q ≤ 37/56 and the displayed inequalities hold, where L(q)=(15680q²+280q−1)/8928. First place the available quarter mass in [1/2,3/4] to minimize M₂. The sign of x²−(3/4)² certifies this minimum. Reflecting the selector by the operation t↦1−t gives the upper q bound.

For a fixed feasible q, set u=√(7q/6−1/192). The interval [u−1/8,u+1/8] stays inside the octave. Its indicator has the required mass and second-degree moment. Its fourth-degree moment is (31/160)L(q). For its two endpoints a and b, the polynomial (x²−a²)(x²−b²) is nonpositive inside the interval and nonnegative outside. The indicator minimizes the integral against this polynomial among all selectors. Matching M₀ and M₂ cancels the lower terms, leaving the asserted sharp fourth-degree bound.

The complement of the lower extremizer for 1−q gives the upper extremizer for q. A convex mixture of the two selectors attains any intermediate z while preserving mass and M₂. At a collapsed slice take the common endpoint directly. For example at q=z=1/2 the constant selector one half has M₂=7/48 and M₄=31/320. A readout that repeats the quadratic channel in place of the quartic channel cannot encode this attainable pair.

## References

- Truth anchor: `D5/S3/Estimation/DecisionRisk/OctaveSelectorMoments.octave_selector_moments`
