# Recovering the extremal octave decision rule

## Abstract

Put J=[1/2,1] and use restricted Lebesgue measure. A rule t is almost everywhere strongly measurable and takes values in [0,1] almost everywhere. Write Mₙ for its unnormalised xⁿ moment. For any real endpoints a,b let I be the indicator of [a,b], evaluated on J. Let C(a,b) be the class of admissible rules t with the same mass M₀ and quadratic moment M₂ as I. Write D for the integral of |t−I| on J and Δ=M₄(t)−M₄(I). Put h=1/2, m=(a+b)/2, and K=min((h+a)(h+b)(b−h), (m+a)(m+b)(b−a)/2). The quartic risk deficit measures how closely the rule is determined at the extremum.

**Theorem 1.1 (A quartic deficit bounds the distance to the extremizer).**

$$\forall \frac{1}{2} \le a \le b, \forall t \in C(a,b),  \frac{(a+\frac{1}{2})(b+\frac{1}{2})(b-a)D^{2}}{16} \le \Delta$$

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/OctaveSelectorStability.selector_quartic_stability` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For h≤a≤b, both entries defining K are at least (h+a)(h+b)(b−a)/2. Substitution gives the original coefficient. The declaration retains the original endpoint arguments for callers.

**Theorem 1.2 (A quartic deficit bounds the distance to the extremizer).**

$$\forall a,b \in \mathbb{R}, \forall t \in C(a,b),  \frac{KD^{2}}{8} \le \Delta$$

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/OctaveSelectorStability.selector_quartic_stability_all_endpoints` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Suppose h≤a<b. The product P(x)=(x²−a²)(x²−b²) changes sign at the two endpoints. Calibration cancels its lower terms and gives Δ=∫|P||t−I|. Factor |P| into the distance to the nearer endpoint and F(x)=(x+a)(x+b)max(|x−a|,|x−b|). From h to m the latter factor is the concave cubic (x+a)(b²−x²), whose minimum is attained at h or m. Beyond m all three positive factors increase. Hence K is the minimum of F on the half-line x≥h.

Put g(x)=|t(x)−I(x)|. Then 0≤g≤1 and its mass is D. A neighborhood of radius s around the two endpoints covers at most 4s of length. Integrating the surviving mass D−4s for 0≤s≤D/4 gives an eighth of D² as a lower bound for the distance-weighted integral. Equivalently, the proof integrates two triangular functions, each of area (D/4)². When b=a+1/4 and a≥h, both candidates for K increase with a. At a=h they are 5/16 and 99/512, so every such band gives Δ≥99D²/4096. Equality of the pointwise factor occurs at a=h and x=5/8. A written threshold argument for h≤a<b≤1 gives the stronger integrated bound Δ≥ab(b−a)D²/2. For an interior band of width 1/4, equality can hold at positive D for its own coefficient ab(b−a)/2. For a>1/2 this coefficient exceeds 3/64. At a=1/2 calibration forces D=0. Along interior equality cases with a decreasing to 1/2 and D decreasing to zero, the ratio Δ/D² tends to 3/64, the sharp uniform infimum. The Lean theorem displayed here proves the pointwise-method coefficient. The written proof is given at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7306211370. Under the uniform probability measure 2 dx on J both the expected loss and the mean absolute rule difference carry the factor two.

**Theorem 1.3 (The extremal rule is unique almost everywhere).**

$$\forall a \ge \frac{1}{2}, b \in \mathbb{R}, \forall t \in C(a,b), \Delta = 0 \iff t = I \text{almost everywhere}$$

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/OctaveSelectorStability.quartic_equality_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Specializing uniqueness to a≥h gives the original signature with its explicit lower endpoint bound.

**Theorem 1.4 (The extremal rule is unique almost everywhere).**

$$\forall a,b \in \mathbb{R}, \forall t \in C(a,b), \Delta = 0 \iff t = I \text{almost everywhere}$$

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/OctaveSelectorStability.quartic_equality_iff_all_endpoints` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For h<a<b the positive coefficient makes the L¹ distance vanish at equality. A reversed or singleton band has zero mass, so its only calibrated rule is zero almost everywhere. For a≤h put c=max(b,h). The product (x²−c²)(t−I) is nonnegative on J and has integral zero by calibration. Its first factor vanishes at most at the single point c on J. Thus the two calibrated moments alone force t=I almost everywhere in this case, and both D and Δ vanish. A nonnegative integrable function of integral zero vanishes almost everywhere for restricted Lebesgue measure on J. The reverse direction follows by integrating two almost everywhere equal functions.

**Theorem 1.5 (Exact exchanges attain the quadratic order).**

$$\forall 0 \le \varepsilon \le \frac{3}{44}, \exists t \in C(\frac{25}{44},\frac{9}{11}): D=\frac{11}{3}\varepsilon \land \Delta=\frac{1525}{1936}\varepsilon^{2}-\frac{25}{72}\varepsilon^{4}$$

*Proof.* Machine-checked in Lean as `D5/S3/Estimation/DecisionRisk/OctaveSelectorStability.quadratic_order_attained` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the interior reference band [25/44,9/11], every 0≤ε≤3/44 admits a selector of the same mass and second moment with the displayed distance and deficit. Move a strip of width ε across the left endpoint and one of width 5ε/6 across the right endpoint in the opposite direction. The quadratic shifts cancel because (9/11)(5/6)²=25/44. Direct integration of the three remaining selected intervals gives the two exact polynomials.

The ratio Δ/D² tends to 13725/234256 as ε decreases to zero. In particular an estimate Δ≥C Dᵖ with p<2 fails for every C>0. At ε=3/44 the left strip reaches 1/2 and the polynomials give D=1/4 and Δ=109575/29984768. The clipped rule has mass below 1/4 for 3/44<ε<12/55. The middle strip empties at 3/22, where the mass starts rising again. At and beyond 12/55 the two outside strips cover the complement on J and have total mass 1/4, with excess quadratic moment 189/3872. The observation model and its fixed-mass feasibility theorem come from https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7301964333 and https://github.com/the-omega-institute/trureturing/pull/37225.

## References

- Truth anchor: `D5/S3/Estimation/DecisionRisk/OctaveSelectorStability.quadratic_order_attained`
- Truth anchor: `D5/S3/Estimation/DecisionRisk/OctaveSelectorStability.quartic_equality_iff`
- Truth anchor: `D5/S3/Estimation/DecisionRisk/OctaveSelectorStability.quartic_equality_iff_all_endpoints`
- Truth anchor: `D5/S3/Estimation/DecisionRisk/OctaveSelectorStability.selector_quartic_stability`
- Truth anchor: `D5/S3/Estimation/DecisionRisk/OctaveSelectorStability.selector_quartic_stability_all_endpoints`
- Dependency: [D5/S3/Estimation/DecisionRisk/OctaveSelectorMoments](OctaveSelectorMoments.md)
