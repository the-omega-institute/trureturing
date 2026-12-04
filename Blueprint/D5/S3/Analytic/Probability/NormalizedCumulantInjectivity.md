# Normalized cumulant injectivity

## Abstract

Four normalized cumulants identify a real separation and variance difference exactly when the asymmetry parameter is nonzero.

For a real parameter a, the four observations are fixed polynomials, homogeneous with weights one and two in a real separation d and a real variance difference delta. The map is defined on all of R², with no positivity condition on delta or on any variance coordinate. The classification includes the polynomial extension at parameters outside the mixture-weight interval.

**Definition 1.1 (Third observation).**

$$\forall (a : \mathbb{R}) (d : \mathbb{R}) (\delta : \mathbb{R}), \left(C_{3}\right)\left(a, d, \delta\right) = a \cdot d^{3} + 3 \cdot d \cdot \delta$$

*Formalization.* `D5/S3/Analytic/Probability/NormalizedCumulantInjectivity.C3` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

C3(a,d,delta) is a d³ + 3 d delta.

**Definition 1.2 (Fourth observation).**

$$\forall (a : \mathbb{R}) (d : \mathbb{R}) (\delta : \mathbb{R}), \left(C_{4}\right)\left(a, d, \delta\right) = \frac{(3 \cdot a^{2} - 1) \cdot d^{4}}{2} + 6 \cdot a \cdot d^{2} \cdot \delta + 3 \cdot \delta^{2}$$

*Formalization.* `D5/S3/Analytic/Probability/NormalizedCumulantInjectivity.C4` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

With A=a², C4(a,d,delta) is (3A−1)d⁴/2 + 6a d² delta + 3 delta².

**Definition 1.3 (Fifth observation).**

$$\forall (a : \mathbb{R}) (d : \mathbb{R}) (\delta : \mathbb{R}), \left(C_{5}\right)\left(a, d, \delta\right) = a \cdot (3 \cdot a^{2} - 2) \cdot d^{5} + 5 \cdot (3 \cdot a^{2} - 1) \cdot d^{3} \cdot \delta + 15 \cdot a \cdot d \cdot \delta^{2}$$

*Formalization.* `D5/S3/Analytic/Probability/NormalizedCumulantInjectivity.C5` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

With A=a², C5(a,d,delta) is a(3A−2)d⁵ + 5(3A−1)d³ delta + 15a d delta².

**Definition 1.4 (Sixth observation).**

$$\forall (a : \mathbb{R}) (d : \mathbb{R}) (\delta : \mathbb{R}), \left(C_{6}\right)\left(a, d, \delta\right) = \frac{(2 - 15 \cdot a^{2} + 15 \cdot (a^{2})^{2}) \cdot d^{6}}{2} + 15 \cdot a \cdot (3 \cdot a^{2} - 2) \cdot d^{4} \cdot \delta + \frac{45}{2} \cdot (3 \cdot a^{2} - 1) \cdot d^{2} \cdot \delta^{2} + 15 \cdot a \cdot \delta^{3}$$

*Formalization.* `D5/S3/Analytic/Probability/NormalizedCumulantInjectivity.C6` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

With A=a², C6(a,d,delta) is (2−15A+15A²)d⁶/2 + 15a(3A−2)d⁴ delta + (45/2)(3A−1)d² delta² + 15a delta³.

**Definition 1.5 (Four-coordinate observation map).**

$$\forall (a : \mathbb{R}) (x : \mathbb{R} \times \mathbb{R}), \phi\left(a, x\right) = (\left(C_{3}\right)\left(a, x.1, x.2\right), \left(C_{4}\right)\left(a, x.1, x.2\right), \left(C_{5}\right)\left(a, x.1, x.2\right), \left(C_{6}\right)\left(a, x.1, x.2\right))$$

*Formalization.* `D5/S3/Analytic/Probability/NormalizedCumulantInjectivity.Phi` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Phi_a sends a real pair (d,delta) to the four observations (C3,C4,C5,C6).

**Theorem 1.6 (Global injectivity classification).**

$$\forall (a : \mathbb{R}), \operatorname{Injective}\left(\phi\left(a\right)\right) \iff a \neq 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/NormalizedCumulantInjectivity.phi_injective_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every real a, Phi_a is injective on all real separation and variance-difference pairs if and only if a is nonzero. At a=0 the two distinct pairs (0,1) and (0,-1) have image (0,3,0,0); for nonzero a, equal observations force equal pairs.

For equal separations, C3 identifies the variance difference unless the separation is zero; at zero separation C6 and injectivity of the real cube give the same conclusion. For unequal separations, homogeneity under (d,delta) ↦ (s d,s² delta) permits a nonzero scale of either sign making the separation difference two. Write the separations as h+1 and h−1 and the variance differences as v+w and v−w. The third observation gives v=−a(h²+1/3)−hw. When h=0 the fourth observation forces w=0, while the fifth would then require a(1+a²)=0. Thus h is nonzero.

Put u=h², z=w/h, and A=a². The fourth observation becomes E=3u z²+2a(3u−1)z+R=0, where R=(1+3A)u+1−A. The discriminant square identity gives A−3(1+A)u−3u²≥0. Since A>0 and u>0, it follows that u<1/3. Let D=(1−u)(A−u), T=−15u²+15(1+A)u+8−7A, J=3u²−3(2+A)u+2A, and K=9(1+5A)u³+15(2−3A−3A²)u²+(9−35A)u−5A(1−A). The fifth and sixth observations, together with E=0, give 15Dz=aT and K+5a(3u+1)Jz=0.

Polynomial combinations, without division by D, now give S=AuT²+10A(3u−1)TD+75RD²=0 and Q=3DK+A(3u+1)JT=0. The exact identity S+5Q=2uW uses W=105u⁴+120(1+A)u³−15(13+16A+13A²)u²−10(1+A)(3+4A+3A²)u−9A(2−A+2A²). On 0<u<1/3, the positive high-degree terms are at most (105/9+40(1+A))u². Their subtraction from the quadratic coefficient leaves 430/3+200A+195A²>0. The linear term is negative, and 2−A+2A²=(A−1)²+A²+A+1 is positive. Hence W<0, contradicting S=Q=0.

For a fixed mixture weight 0<p<1/2, the polynomial parameter is a=1−2p and the common cumulant factor is b=p(1−p)>0. The separation and variance-difference coordinates attached to the original five variables are d=(x1−x2)/(1−p), e=−x2/(1−p), delta=y1−y2−y3, and gamma=−y3. The companion ManoleHoFiniteSum theorem proves the coefficient correspondence from its six finite-sum equations to equality of all four observations and supplies the order-five witness. These are separate from this polynomial theorem. At a=±1 these formulas still define a polynomial map, although division of mixture cumulants by b would no longer define them. No probability domain beyond 0<p<1/2, statistical inverse rate, estimator rate, or uniform endpoint constant is asserted.

**Theorem 1.7 (Collision of the first three observations).**

$$\forall (a : \mathbb{R}), (a \neq 0) \to \exists (d : \mathbb{R}), \exists (e : \mathbb{R}), \exists (\delta : \mathbb{R}), \exists (gamma : \mathbb{R}), (((d - e = 2) \land (\left(C_{3}\right)\left(a, d, \delta\right) = \left(C_{3}\right)\left(a, e, gamma\right))) \land (\left(C_{4}\right)\left(a, d, \delta\right) = \left(C_{4}\right)\left(a, e, gamma\right))) \land (\left(C_{5}\right)\left(a, d, \delta\right) = \left(C_{5}\right)\left(a, e, gamma\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/NormalizedCumulantInjectivity.prefix_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every nonzero real a there are two real pairs with separation difference exactly two and equal third, fourth and fifth observations. Two applications of the intermediate value theorem construct the collision; no variance positivity is imposed.

Write A=a²>0 and H(u)=A−3(1+A)u−3u². Since H(0)>0 and H(1/3)<0, continuity gives a root r with 0<r<1/3. The equation H(r)=0 also gives r<A. Thus B(u)=(1−u)(A−u), the auxiliary polynomial previously denoted D, is positive on [0,r]. For z=aT/(15B), the identity S=75B²E follows by polynomial expansion. Also S(0)=−5A²(1+A)<0. At r, the completed-square identity 3rE=(3rz+a(3r−1))²−H(r) gives E≥0, hence S(r)≥0. A second application of the intermediate value theorem gives a root u in (0,r], including the endpoint when S(r)=0.

Set h=sqrt(u), z=aT/(15B), v=−a(u+1/3)−uz, and form d0=h+1, e0=h−1, delta0=v+hz, gamma0=v−hz. The separation difference is two. The third discrepancy vanishes identically; the fourth is −4hE; the fifth is (4/3)(15Bz−aT)+10a(1−u)E. Both E and 15Bz−aT vanish, so all three prefix observations coincide.

**Theorem 1.8 (Weighted homogeneity of C3).**

$$\forall (a : \mathbb{R}) (d : \mathbb{R}) (\delta : \mathbb{R}) (s : \mathbb{R}), \left(C_{3}\right)\left(a, s \cdot d, s^{2} \cdot \delta\right) = s^{3} \cdot \left(C_{3}\right)\left(a, d, \delta\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/NormalizedCumulantInjectivity.c3_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all real a,d,delta,s, scaling d by s and delta by s² scales C3 by s^3. This public alias of the private scaling supplier is consumed by the analytic obstruction.

**Theorem 1.9 (Weighted homogeneity of C4).**

$$\forall (a : \mathbb{R}) (d : \mathbb{R}) (\delta : \mathbb{R}) (s : \mathbb{R}), \left(C_{4}\right)\left(a, s \cdot d, s^{2} \cdot \delta\right) = s^{4} \cdot \left(C_{4}\right)\left(a, d, \delta\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/NormalizedCumulantInjectivity.c4_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all real a,d,delta,s, scaling d by s and delta by s² scales C4 by s^4. This public alias of the private scaling supplier is consumed by the analytic obstruction.

**Theorem 1.10 (Weighted homogeneity of C5).**

$$\forall (a : \mathbb{R}) (d : \mathbb{R}) (\delta : \mathbb{R}) (s : \mathbb{R}), \left(C_{5}\right)\left(a, s \cdot d, s^{2} \cdot \delta\right) = s^{5} \cdot \left(C_{5}\right)\left(a, d, \delta\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/NormalizedCumulantInjectivity.c5_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all real a,d,delta,s, scaling d by s and delta by s² scales C5 by s^5. This public alias of the private scaling supplier is consumed by the analytic obstruction.

**Theorem 1.11 (Weighted homogeneity of C6).**

$$\forall (a : \mathbb{R}) (d : \mathbb{R}) (\delta : \mathbb{R}) (s : \mathbb{R}), \left(C_{6}\right)\left(a, s \cdot d, s^{2} \cdot \delta\right) = s^{6} \cdot \left(C_{6}\right)\left(a, d, \delta\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/Probability/NormalizedCumulantInjectivity.c6_scale` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For all real a,d,delta,s, scaling d by s and delta by s² scales C6 by s^6. This public alias of the private scaling supplier is consumed by the analytic obstruction.

## References

- Truth anchor: `D5/S3/Analytic/Probability/NormalizedCumulantInjectivity.C3`
- Truth anchor: `D5/S3/Analytic/Probability/NormalizedCumulantInjectivity.C4`
- Truth anchor: `D5/S3/Analytic/Probability/NormalizedCumulantInjectivity.C5`
- Truth anchor: `D5/S3/Analytic/Probability/NormalizedCumulantInjectivity.C6`
- Truth anchor: `D5/S3/Analytic/Probability/NormalizedCumulantInjectivity.Phi`
- Truth anchor: `D5/S3/Analytic/Probability/NormalizedCumulantInjectivity.c3_scale`
- Truth anchor: `D5/S3/Analytic/Probability/NormalizedCumulantInjectivity.c4_scale`
- Truth anchor: `D5/S3/Analytic/Probability/NormalizedCumulantInjectivity.c5_scale`
- Truth anchor: `D5/S3/Analytic/Probability/NormalizedCumulantInjectivity.c6_scale`
- Truth anchor: `D5/S3/Analytic/Probability/NormalizedCumulantInjectivity.phi_injective_iff`
- Truth anchor: `D5/S3/Analytic/Probability/NormalizedCumulantInjectivity.prefix_collision`
