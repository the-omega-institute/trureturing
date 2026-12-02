# Shared legs in rational Cayley coordinates

## Abstract

Can a shared spherical leg preserve the endpoint when the two routes turn different numbers of times?

A two-turn spherical route has legs A,B,C and two signed right turns whose turn signs have product σ. Its endpoint-distance cosine is T=cos A cos B cos C+σ sin A sin C. A one-turn route of the same length sharing the first outer leg has endpoint cosine U=cos A cos(B+C). Sharing the middle leg gives V=cos B cos(A+C). Reversing the three-leg order covers the other outer leg, and exchanging the one-turn legs preserves its endpoint cosine. The source geometry takes strictly positive legs with total length below π/2. Its endpoint cosine formulas supply the geometric input to the rational identities. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7320222280

Write a=tan(A/2), b=tan(B/2), c=tan(C/2). For a rational setting x, write C(x)=(1−x²)/(1+x²) and S(x)=2x/(1+x²). The algebraic criterion assumes 0<a≤1, b>0 and c≠0. Thus A may reach a right angle, B can extend up to π, and c may have either sign. Define F=−S(c)[C(a)S(b)+σS(a)] and G=−[C(b)+σ]S(a)S(c). Write M for U=T, J for σ=−1 and S(a)=C(a)S(b) together, and W for the existence of a positive rational right triangle of area one.

**Theorem 1.1 (Exact endpoint gaps and the rational area-one obstruction).**

$$U - T = F \land V - T = G \land V \neq T \land (M \iff J) \land (M \Rightarrow W)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/WrappedGyroscope/CayleySharedLegGap.shared_leg_criterion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The endpoint differences are U−T=F and V−T=G. The middle difference is nonzero because −1<C(b)<1 and neither sine factor vanishes. The outer endpoint-distance cosines agree precisely when σ=−1 and S(a)=C(a)S(b). Indeed the gap vanishes when its bracket vanishes, and C(a)≥0 and S(a),S(b)>0. An outer match then forces C(a)>0. Equal endpoint-distance cosines permit a rotation of the starting azimuth to align the endpoints.

In such a match take t=S(b), X=1/C(a), Y=|C(b)|. The circle identities give X²=1+t² and Y²=1−t², so X>Y≥0. The positive rational legs (X+Y)/t and (X−Y)/t with hypotenuse 2/t satisfy Pythagoras and have area one. The Lean statement proves existence of this triangle from a match. Fermat’s right-triangle theorem excludes a rational right triangle of area one and gives the numerical obstruction in the source. This last number-theoretic implication is external to the registered declarations. https://kconrad.math.uconn.edu/blurbs/ugradnumthy/congnumber.pdf

For the following identity take any rational p, set a=b=c=p⁻¹ and take opposite turn signs, σ=−1. The inverse at p=0 is zero in ℚ. Let g(q) denote this opposite-sign equal-setting gap at 1/q. Write B for the uniform estimate 8/(q²+1)≤8−q⁴g(q)≤24/(p²+1) whenever q²≥p².

**Theorem 1.2 (The opposite-sign error at a common setting).**

$$U - T = \frac{8p^{2}}{(p^{2} + 1)^{3}} \land B$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/WrappedGyroscope/CayleySharedLegGap.equal_setting_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a=b=c=1/p and σ=−1 the gap is S(1/p)²[1−C(1/p)], which simplifies to the displayed fraction. The rational identity also includes p=0 under totalized inversion. In the source geometry an integer p≥4 gives positive legs and total length below π/2. For p=5 the cosine gap is 25/2197. For s=q²/(1+q²) the scaled deficit is 8(1+s+s²)/(1+q²). Since 0≤s≤1 this proves B, including both signs and zero. Thus q⁴g(q) approaches 8 as |q| grows, uniformly on each indicated tail.

## References

- Truth anchor: `D5/S3/Geometry/WrappedGyroscope/CayleySharedLegGap.equal_setting_gap`
- Truth anchor: `D5/S3/Geometry/WrappedGyroscope/CayleySharedLegGap.shared_leg_criterion`
