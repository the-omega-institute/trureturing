# The feasible region for erased-height clock moments

## Abstract

Let A consist of the almost everywhere strongly measurable selectors t on J=[1/2,1] with 0 ≤ t ≤ 1 almost everywhere for restricted Lebesgue measure. Write Mₙ(t) for the integral of xⁿt(x) over J, and set L(q)=(15680q²+280q−1)/8928. For every pair of real coordinates (q,z), the following equivalence gives the attainable region.

**Theorem 1.1 (A sharp pair of moment coordinates).**

$$(\exists t \in A, (M_{0}(t),M_{2}(t),M_{4}(t)) = (\frac{1}{4},\frac{7}{24}q,\frac{31}{160}z)) \iff \frac{19}{56} \le q \le \frac{37}{56} \land L(q) \le z \le 1-L(1-q)$$

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/OctaveSelectorMoments.octave_selector_moments` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In the height-erased clock experiment a controller chooses an outer radius with conditional probability t(x) at scaled height x. The raw limiting height law is x⁻² dx. Weighting by x² and normalizing gives the second-moment-weighted law 2 dx. Under that law, with action d equal to 1 for the outer radius and 0 otherwise, E[d]=2M₀(t) and E[x²d]=2M₂(t) specify the calibrated rules. The loss x⁴d has risk E[x⁴d]=2M₄(t). Optimizing this bounded loss over the calibrated rules gives the two endpoints. The factors 7/24 and 31/160 are the full-panel integrals of x² and x⁴. The experiment reads q and z as the fourth and sixth clock coordinates after the second is matched.

First place the available quarter mass in [1/2,3/4] to minimize M₂. The sign of x²−(3/4)² certifies this minimum. The complementary rule t↦1−t gives the upper q bound.

For a fixed feasible q, set u=√(7q/6−1/192). The interval [u−1/8,u+1/8] stays inside the octave. Its indicator has the required mass and second-degree moment. Its fourth-degree moment is (31/160)L(q). For its two endpoints a and b, the polynomial (x²−a²)(x²−b²) is nonpositive inside the interval and nonnegative outside. The indicator minimizes the integral against this polynomial among all selectors. Matching M₀ and M₂ cancels the lower terms, leaving the asserted sharp fourth-degree bound.

The complement of the lower extremizer for 1−q gives the upper extremizer for q. A convex mixture of the two selectors attains any intermediate z while preserving mass and M₂. At a collapsed slice take the common endpoint directly. For example at q=z=1/2 the constant selector one half has M₂=7/48 and M₄=31/320. A readout that repeats the quadratic channel in place of the quartic channel misses this attainable pair.

For the clock application with leg ratio r, write dᵣ=2r/(1+r²). The model gives q=1/2−dᵣ/4 and z=1/2−3dᵣ/[2(3+dᵣ²)]. At r=14/5 the target (151/442,73303/332246) exceeds the upper quartic bound. At r=3 the target (7/20,13/56) lies between 1121/4960 and 1179/4960. These are applications to the limiting octave. The independent-flip extension uses the same height-dependent decision rule with two decoder rates. The fixed-mass experiment and the decoder follow-up appear in the omega-unification research discussion at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7301964333 and https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7302372356.

## References

- Truth anchor: `D5/S3/Estimation/DecisionRisk/OctaveSelectorMoments.octave_selector_moments`
