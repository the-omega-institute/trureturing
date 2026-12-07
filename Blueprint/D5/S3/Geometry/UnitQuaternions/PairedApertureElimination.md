# Recovering the transverse product from native bilateral apertures

## Abstract

When do three fixed squared Hamilton exposures distinguish an axial product from a transverse one?

Each exposure is the squared scalar part of LqR*, with L and R native quaternion half-units. For q=(a,b,c,d), the three specified address pairs give u=c² and P±=(a+b±(c+d))²/4. Earlier data give a², b² and S=c²+d². Write K=a²+b², h=2ab, y=2cd, z=2(P₊+P₋)−K−S, and p=P₊−P₋. These are raw homogeneous measurements. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7333676199

Set V=4a²b², W=4u(S−u). When K differs from S, write E for [p²−KS−Sz−(z²−V−W)/2]/(K−S).

**Theorem 1.1 (The paired products and a fourth address).**

$$E = y$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PairedApertureElimination.cross_recovery` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The data determine h+y, h², y² and p²=(K+h)(S+y). They therefore determine the unordered pair of signed products. A genuine exchange of different products forces h=−y and K=S. With b²<a², the sign of p selects a fourth native gate with squared reading (a−b+sign(p)(c+d))²/4, choosing plus at zero. In the exchange case |c+d|=|a−b| and the measured fourth value is S+y. Thus equal extended data identify y for either sign of a when b²<a². At equality the two unit signals (1,1,1,−1)/2 and (1,−1,−1,−1)/2 have identical six-entry records, zero contrast and zero fourth exposure, while y is −1/2 and +1/2. In the region b²>a², the unit signals (1,3,1,−3)/√20 and (1,−3,1,3)/√20 have the same records and zero fourth exposure with y equal to −3/10 and +3/10.

Write N for the existence of a decoder of y from the initial three fixed readings and the earlier squared data that works for every unit signal with a>|b|.

**Theorem 1.2 (A balanced family defeating the fixed three-address decoder).**

$$\neg N$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/PairedApertureElimination.balanced_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The signals (a,b,a,−b) and (a,−b,a,b) always have equal initial records, with respective transverse products −2ab and 2ab. Their positive fourth gate measures (a−b)² and (a+b)². Taking a=3/√20 and b=1/√20 gives unit signals satisfying the strict positive-lift condition. Their fourth readings are 1/5 and 4/5. A separate geometric construction realizes a collision with actual positive three-leg paths. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7333710206

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PairedApertureElimination.balanced_obstruction`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/PairedApertureElimination.cross_recovery`
- Dependency: [D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment](HurwitzEndpointMoment.md)
