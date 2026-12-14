# Minimum leg count at prescribed velocity moments

## Abstract

The two-leg proper-time threshold determines the minimum number of positive-duration causal legs.

Fix an inertial frame with light speed one and total coordinate duration T > 0. A path realizes (m, s, h) if its causal velocities have weighted mean m and weighted square speed s, and its proper time is Th. The normalized duration of every leg is strictly positive. Causality permits unit speeds, which contribute zero proper time.

Write a = ||m||, V = s - a², and U = sqrt(1 - s). In a nonzero real inner product space the admissible data have a² ≤ s ≤ 1 and L ≤ h ≤ U. The endpoint L is the lower function in WorldlineProperTimeMoments.properTime_moments. The formulas use Realizes for the stated path conditions and Along(e, p) when each velocity in p is a signed multiple of e. The function twoLegLower is H below.

**Theorem 1.1 (One leg and zero variance).**

$$\forall (E : Type)[\operatorname{NormedAddCommGroup}(E)][\operatorname{InnerProductSpace}(\mathbb{R} , E)](m : E)(s,h : \mathbb{R}), ((\exists p, \operatorname{length}(p) = 1 \land \operatorname{Realizes}(m , s , h , p)) \Leftrightarrow s = \left\lVert m \right\rVert^{2} \land s \le 1 \land h = \sqrt{1-s}) \land (s = \left\lVert m \right\rVert^{2} \Rightarrow \forall p, \operatorname{Realizes}(m , s , h , p) \Rightarrow \forall z \in p, z.2 = m)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/WorldlineProperTimeMinimalLegs.one_leg_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry: Proper time from segments*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/33cc29623a4fa40d16ca479cb862b905d5ccecc9/books/quantum-geometry/en/ch17-lorentz-geometry.md#174-worldline-segments-and-proper-time-sec-proper-time-segments>.

*Commentary.*

One leg is possible exactly when s = a² ≤ 1 and h = U. Its weight is one and its velocity is m. In any realizing path with s = a², each velocity equals m. The weighted sum of ||v - m||² is s - a², so strict positivity of the durations forces every summand to vanish. This statement also holds in the zero spatial space.

**Theorem 1.2 (Exact two-leg interval).**

$$\forall (E : Type)[\operatorname{NormedAddCommGroup}(E)][\operatorname{InnerProductSpace}(\mathbb{R} , E)][\operatorname{Nontrivial}(E)](m : E)(s,h : \mathbb{R}), \left\lVert m \right\rVert^{2} < s \Rightarrow (((\exists p, \operatorname{length}(p) = 2 \land \operatorname{Realizes}(m , s , h , p)) \Leftrightarrow s \le 1 \land \operatorname{twoLegLower}(\left\lVert m \right\rVert , s) \le h \land h \le \sqrt{1-s}) \land ((\exists p, \operatorname{length}(p) = 2 \land \operatorname{Realizes}(m , s , h , p)) \Rightarrow \exists e, \left\lVert e \right\rVert = 1 \land \left\lVert m \right\rVert \cdot e = m \land \exists p, \operatorname{length}(p) = 2 \land \operatorname{Realizes}(m , s , h , p) \land \operatorname{Along}(e , p)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/WorldlineProperTimeMinimalLegs.two_leg_range` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry: Proper time from segments*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/33cc29623a4fa40d16ca479cb862b905d5ccecc9/books/quantum-geometry/en/ch17-lorentz-geometry.md#174-worldline-segments-and-proper-time-sec-proper-time-segments>.

*Commentary.*

For V > 0 put H = (1 - a) sqrt((1 - s)/(1 - 2a + s)). Exactly two legs are possible if and only if s ≤ 1 and H ≤ h ≤ U. Given any two-leg realization, a collinear pair also exists along a unit direction e with m = a e.

For s < a the established lower endpoint is H. For a ≤ s, sort the speed magnitudes as u ≤ v and put weight p on v. The reverse triangle inequality gives pv - (1 - p)u ≤ a. The second moment is uv + (v - u)(pv - (1 - p)u) ≤ a + (1 - a)u. Hence both speeds are at least r = (s - a)/(1 - a). Each clock factor f satisfies f² ≤ f sqrt(1 - r²). Averaging gives the bound H for s < 1. At s = 1 the two-leg interval is the singleton {0}.

For sufficiency choose e along m, or any unit e if m = 0. Vary b over [sqrt(s) - a, 1 - a]. The signed speeds along e are a + b and a - V/b, with weights V/(V + b²) and b²/(V + b²). Both speeds increase with b and their endpoints are (sqrt(s), -sqrt(s)) and (1, (a - s)/(1 - a)). The weights stay positive and the moments are fixed. The continuous clock joins U to H. At s = 1 the parameter interval collapses and the signed speeds are ±1 with weights (1 ± a)/2.

**Theorem 1.3 (Exact minimum of three legs and an explicit realization).**

$$\forall (E : Type)[\operatorname{NormedAddCommGroup}(E)][\operatorname{InnerProductSpace}(\mathbb{R} , E)][\operatorname{Nontrivial}(E)](m : E)(s,h : \mathbb{R}), \mathrm{let}\,G = s \le 1 \land \operatorname{lower}(\left\lVert m \right\rVert , s) \le h \land h < \operatorname{twoLegLower}(\left\lVert m \right\rVert , s),\,(G \Leftrightarrow \operatorname{MinimumThree}(m , s , h)) \land (G \Leftrightarrow \exists e, \left\lVert e \right\rVert = 1 \land \left\lVert m \right\rVert \cdot e = m \land \exists t, 0 \le t \land t < \frac{s-\left\lVert m \right\rVert}{1-\left\lVert m \right\rVert} \land \mathrm{let}\,w = \frac{1-s}{1-t^{2}},\,\operatorname{Realizes}(m , s , h , [(w , -t \cdot e),(\frac{1-w+(\left\lVert m \right\rVert+wt)}{2} , e),(\frac{1-w-(\left\lVert m \right\rVert+wt)}{2} , -e)])) \land (G \Rightarrow \left\lVert m \right\rVert < s \land s < 1)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/WorldlineProperTimeMinimalLegs.three_legs_below` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* The Omega Institute (2026). *Quantum Geometry: Proper time from segments*. URL: <https://github.com/the-omega-institute/trureturing-books/blob/33cc29623a4fa40d16ca479cb862b905d5ccecc9/books/quantum-geometry/en/ch17-lorentz-geometry.md#174-worldline-segments-and-proper-time-sec-proper-time-segments>.

*Commentary.*

The clock gap s ≤ 1 and L ≤ h < H is equivalent to minimum length three. MinimumThree requires a three-leg realization and requires each realizing list to have length at least three. Normalized duration excludes the empty list. The gap forces a < s < 1 and a² < s. Any zero-variance realization gives a singleton with the same clock, so minimum three forces positive variance. For positive variance the two-leg theorem supplies a pair whenever h ≥ H.

The clock gap is also equivalent to the existence of the displayed signed-speed realization. Take signed speeds -t, +1, -1 with 0 ≤ t < r = (s - a)/(1 - a) along a unit e with m = a e. The weights in that order are w = (1 - s)/(1 - t²), (1 - w + (a + wt))/2 and (1 - w - (a + wt))/2. The negative-null weight is strictly positive because w(1 + t) < 1 - a. The positive-null weight is at least as large, and w > 0.

For these data the normalized clock (1 - s)/sqrt(1 - t²) increases from 1 - s at t = 0 to H at t = r. The weight of the negative-null leg vanishes at t = r, where the two-leg theorem supplies a pair. For s ≤ a in the feasible moment class the lower endpoint equals H, including the rest-and-null boundary s = a. At s = 1 the endpoints coincide at zero.

The nonzero-space assumption is needed to construct an axis. At m = 0, s = 1/2 and h = 1/2 the scalar clock gap holds. In the zero space every velocity has squared norm zero.

For admissible data the minimum is one when V = 0, two when V > 0 and h ≥ H, and three when V > 0 and h < H. Collinear paths suffice throughout. Three distinct velocities can also realize data with a smaller minimum. Equal durations at 0 and ±sqrt(3)/2 give a = 0, s = 1/2 and h = 2/3, above H = 1/sqrt(3).

In Quantum Geometry §17.4 the velocities ±3/5 give a = 0 and s = 9/25. Here L = 16/25, H = sqrt((16/25)/(34/25)) = 4/sqrt(34), and U = 4/5. For T = 10 the two-leg proper times run from 40/sqrt(34) to 8. The lower proper time 32/5 requires three legs and is realized by rest and opposite null legs with durations 32/5, 9/5 and 9/5.

The exact threshold and the signed-speed constructions are the accepted result of trureturing issue #44272, comment 7703863517. The causal length model and the unconditional moment interval are inherited from WorldlineProperTimeMoments.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/WorldlineProperTimeMinimalLegs.one_leg_iff`
- Truth anchor: `D5/S3/Geometry/Lorentz/WorldlineProperTimeMinimalLegs.three_legs_below`
- Truth anchor: `D5/S3/Geometry/Lorentz/WorldlineProperTimeMinimalLegs.two_leg_range`
- Dependency: [D5/S3/Geometry/Lorentz/WorldlineProperTimeMoments](WorldlineProperTimeMoments.md)
