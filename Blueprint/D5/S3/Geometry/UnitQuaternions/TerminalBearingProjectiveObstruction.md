# Projective samples do not determine the terminal tangent line reading

## Abstract

Two signed native gate routes through the same projective samples give different terminal line readings.

**Definition 1.1 (Determinacy from projective samples, signed endpoints and Gram determinant).**

$$C: \forall x, r, s, \operatorname{SharedData}\left(x, r, s\right) \Rightarrow \operatorname{A}\left(x, r\right)^{2} = \operatorname{A}\left(x, s\right)^{2}$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/TerminalBearingProjectiveObstruction.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The starting lift x is a rational quaternion. Each schedule r or s is an ordered pair of native gate addresses from 0 through 63. The first gate applies to x and the second applies to its signed output. With left and right scalar-positive units a and b, a gate acts by q ↦ a q conjugate(b).

SharedData requires both traces to consist of unit lifts with orthogonal endpoints and both leg dots strictly above −1. The signed final lifts are equal, and the middle lifts agree up to sign. The latter is equality of their unoriented projective lines for unit lifts. The two three-lift Gram determinants are equal and strictly positive.

A compares the direct and two-leg terminal tangents by their dot product, using the final lift as the initial tangent to both paths. The transports use F(a,b,u) = u − ((u·b)/(1 + a·b))(a + b) on the specified signed lifts. For a trace x → m → y, A is the dot of F(x,y,y) and F(m,y,F(x,m,y)). Squaring the dot product gives the line reading. [Transport formula](https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7403976185)

**Theorem 1.2 (Opposite middle lifts give different squared comparisons).**

$$\neg C$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/TerminalBearingProjectiveObstruction.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take x = 1, y = j and m = (−1, 1, −1, 1)/2, with the real coordinate first. Addresses (21, 52) send 1 to m and then to +j. Addresses (59, 41) send 1 to −m and then to +j. In the address 8ℓ + r, ℓ indexes the left rotor and r the right rotor. The four rotor-index pairs are (2, 5), (6, 4), (7, 3) and (5, 1). Each factor list puts the positive sign first and varies the last sign fastest. [Signed routes](https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7404025436)

The two leg dots are (−1/2, −1/2) on the first trace and (1/2, 1/2) on the second. Both have squared overlaps (1/4, 1/4, 0), in the order first leg, second leg, endpoints. Their Gram determinants are 1 − (1/2)² − (1/2)² = 1/2.

With launch tangent j, the direct terminal vector is (−1, 0, 0, 0). The intermediate tangents are (1/2, 1/2, 1/2, 1/2) through m and (−1/2, 1/6, 5/6, 1/6) through −m. The respective terminal tangents are (1, 0, 0, 0) and (−7/9, 4/9, 0, 4/9). Their direct comparisons are −1 and 7/9, so the squared readings are 1 and 49/81.

The short arc on the round sphere is chosen for each pair of signed lifts. Projecting the samples identifies m with −m while the chosen arcs still depend on these lifts. The result concerns the explicit rational transport on two-gate traces.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/TerminalBearingProjectiveObstruction.claim`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/TerminalBearingProjectiveObstruction.result`
- Dependency: [D5/S3/Geometry/UnitQuaternions/TerminalTangentBearing](TerminalTangentBearing.md)
- Dependency: [D5/S3/Quantum/AURICOmega/HurwitzGateRelation](../../Quantum/AURICOmega/HurwitzGateRelation.md)
