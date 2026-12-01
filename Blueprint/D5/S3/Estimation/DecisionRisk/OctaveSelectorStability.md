# Recovering the extremal octave decision rule

## Abstract

Put J=[1/2,1] and use restricted Lebesgue measure. A rule t is almost everywhere strongly measurable and takes values in [0,1] almost everywhere. Write Mₙ for its unnormalised xⁿ moment. For a≥1/2 and real b let I be the indicator of [a,b], evaluated on J. Let C(a,b) be the class of admissible rules t with the same mass M₀ and quadratic moment M₂ as I. Write D for the integral of |t−I| on J and Δ=M₄(t)−M₄(I). The quartic risk deficit measures how closely the rule is determined at the extremum.

**Theorem 1.1 (A quartic deficit bounds the distance to the extremizer).**

$$\forall \frac{1}{2} \le a \le b, \forall t \in C(a,b),  \frac{(a+\frac{1}{2})(b+\frac{1}{2})(b-a)D^{2}}{16} \le \Delta$$

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/OctaveSelectorStability.selector_quartic_stability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product P(x)=(x²−a²)(x²−b²) is nonpositive on the reference band and nonnegative outside. Since the constant and quadratic parts have equal integrals for the two rules, Δ is exactly the integral of |P| |t−I|. The farther endpoint is at distance at least (b−a)/2. On J the remaining two factors x+a and x+b are bounded below by a+1/2 and b+1/2. These three factors multiply the distance to the nearer endpoint.

If h=|t−I|, then 0≤h≤1 and its mass is D. A neighborhood of radius s around the two endpoints covers at most 4s of length. Integrating the surviving mass D−4s for 0≤s≤D/4 gives an eighth of D² as a lower bound for the distance-weighted integral. Equivalently, the proof integrates two triangular functions, each of area (D/4)². For width 1/4 the coefficient is at least 5/256. Thus a small raw quartic deficit controls the actual L¹ discrepancy throughout the fixed-width family. Under the second-moment-weighted probability 2 dx both the expected loss and the mean absolute rule difference carry the factor two.

**Theorem 1.2 (The extremal rule is unique almost everywhere).**

$$\forall a \ge \frac{1}{2}, b \in \mathbb{R}, \forall t \in C(a,b), \Delta = 0 \iff t = I \text{almost everywhere}$$

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/OctaveSelectorStability.quartic_equality_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For b>a the positive coefficient makes the L¹ distance vanish at equality. For b≤a the band is empty or a singleton, and matching its zero mass forces t=0 almost everywhere. A nonnegative integrable function of integral zero vanishes almost everywhere for restricted Lebesgue measure on J. The reverse direction follows by integrating two almost everywhere equal functions.

**Theorem 1.3 (Exact exchanges attain the quadratic order).**

$$\forall 0 \le \varepsilon \le \frac{3}{44}, \exists t \in C(\frac{25}{44},\frac{9}{11}): D=\frac{11}{3}\varepsilon \land \Delta=\frac{1525}{1936}\varepsilon^{2}-\frac{25}{72}\varepsilon^{4}$$

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/OctaveSelectorStability.quadratic_order_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the interior reference band [25/44,9/11], every 0≤ε≤3/44 admits a selector of the same mass and second moment with the displayed distance and deficit. Move a strip of width ε across the left endpoint and one of width 5ε/6 across the right endpoint in the opposite direction. The quadratic shifts cancel because (9/11)(5/6)²=25/44. Direct integration of the three remaining selected intervals gives the two exact polynomials.

The ratio Δ/D² tends to 13725/234256 as ε decreases to zero. In particular an estimate Δ≥C Dᵖ with p<2 fails for every C>0. At ε=3/44 the left strip reaches 1/2 and the polynomials give D=1/4 and Δ=109575/29984768. Larger ε clips this strip and loses mass. The optimal uniform coefficient at width 1/4 remains open here. The observation model and its fixed-mass feasibility theorem come from https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7301964333 and https://github.com/the-omega-institute/trureturing/pull/37225.

## References

- Truth anchor: `D5/S3/Estimation/DecisionRisk/OctaveSelectorStability.quadratic_order_attained`
- Truth anchor: `D5/S3/Estimation/DecisionRisk/OctaveSelectorStability.quartic_equality_iff`
- Truth anchor: `D5/S3/Estimation/DecisionRisk/OctaveSelectorStability.selector_quartic_stability`
- Dependency: [D5/S3/Estimation/DecisionRisk/OctaveSelectorMoments](OctaveSelectorMoments.md)
