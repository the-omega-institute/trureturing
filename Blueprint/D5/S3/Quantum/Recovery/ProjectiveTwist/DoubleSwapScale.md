# Double-swap reflection: exact signal and nonzero scale polynomial

## Abstract

Double-swap reflection: exact signal and nonzero scale polynomial

## The four coherent deficits

Wenlin Zhang (AlyciaBHZ) derived the four-deficit identity and fixed-ratio filter in source commit a944cc88fc7f58464ed10ec36bf582d106d3d403, with the physical transport described in #39256 and #41699. The author's reported exact replay comprised 5,040 literal Gram deficit checks and 2,520 coherent-phase checks.

For actual conjugate phase pairs c+is, c−is and d+it, d−it, put c²+s²=d²+t²=1 and γ=2δ(1−δ). The four reduced observations are A=2γs², B=2γt², X=γ(1−cd−st), and Y=γ(1−cd+st). Direct polynomial normalization gives (Y−X)²=AB over a field, even without the unit-circle equalities. With both unit-circle equalities, the gap G=2(X+Y)−A−B is 2γ(c−d)² and γG=2XY. If γ>0 and c≠d, G>0 and γ=2XY/G. Four distinct phases imply c≠d because c=d would give s²=t² and hence s=t or s=−t, identifying two of the phases.

The circle equations justify both factorizations. A zero signal or coincident centers can make G zero, so division requires G≠0, supplied by positivity under the stated physical premises. For real c,d,s,t and 0<δ<1/4 the physical signal is positive. Algebraically, for any two elements δ, ε of a linearly ordered field with δ<1/4 and ε<1/4, equality 2δ(1−δ)=2ε(1−ε) gives (δ−ε)(1−δ−ε)=0. The second factor is positive, proving branch uniqueness. The two bounds select the same branch of the quadratic. For example δ=1/8 and ε=7/8 give the same signal.

## Fixed-ratio intensity split

For a fixed positive ratio r=u/v with reciprocal j=v/u, take k=uv>0, so u²=rk and v²=jk. The determinant-one companion deficit of a squared source overlap s is D(s,ρ)=1−4s²(1−(1−s)ρ), where ρ is the inverse product of the two source intensities. The literal residual is (D(Q,k)−D(P,k))²−D(U,rk)D(V,jk). The four-deficit identity makes its vanishing necessary in the actual matched chart.

Let U,V be the two reflection-pair squared overlaps and P,Q the cross overlaps. Write z=P+Q and w=P−Q, a=1−4U², m=1−4V², b=4U²(1−U), n=4V²(1−V), c=4wz, and d=w(3z²+w²−4z). Over a field, substituting u²=rk and v²=jk gives (c+dk)²−(a+bu²)(m+nv²)=(d²−brnj)k²+(2cd−anj−brm)k+c²−am. Expanding the literal deficits gives exactly this same quadratic.

**Theorem 1.1 (The scale polynomial cannot vanish identically).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale.physicalScalePolynomial`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale.physicalScalePolynomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over any field with a linear order and compatible strict ordered-ring structure, assume 0≤U<1, 0≤V, w≥0, z≥w+1/2, w²=(1−U)(1−V), r>0 and rj=1. With the six quantities above, the three coefficients d²−brnj, 2cd−anj−brm and c²−am cannot all vanish.

At w=0 the width identity and 1−U>0 give V=1. Then c=d=n=0 and m=−3. If U>0, b>0 and the linear coefficient is 3br>0. If U=0, a=1 and the constant coefficient is 3. These cases handle the collapsed width, including U=0.

For w>0, positivity of j follows from r>0 and rj=1. Because w²>0 and 1−U>0, the width identity implies 1−V>0. Since z≥w+1/2, c>0, and the equality c²=am forces am>0. If a,m were positive, U,V<1/2 and the width identity would give w>1/2. The lower bound on z gives c²>1, while a,m≤1 by nonnegativity of the squares give am≤1. Consequently a,m<0 and U,V>1/2. If UV≤1/3 then U,V≤2/3, whence w≥1/3, z≥5/6, c≥10/9 and −a,−m≤7/9. Since (10/9)²>(7/9)², this contradicts c²=am, proving UV>1/3.

Now b,n>0. Vanishing of the linear coefficient forces d<0 since c>0, a,m<0 and r,j>0. The quadratic coefficient and reciprocity give d²=bn=(4wUV)² by the width identity. Since 4wUV>0, d=−4wUV. Dividing by w yields 3z²+w²−4z+4UV=0. Yet the left side equals 3(z−2/3)²+w²+4(UV−1/3)>0.

The nonnegative bounds on U,V set the scalar overlap domain and give 1+2U,1+2V>0 in the sign argument. The upper bound U<1 makes 1−U positive and, with the width identity, determines V=1 at zero width or V<1 at positive width. For example (U,V,w)=(1/2,1,0) satisfies the width identity and U<1 with V=1, and (3/2,3/2,1/2) satisfies the width identity at positive width with V>1 when the upper bound on U is absent. Nonnegative width orders the cross overlaps and selects the two cases of the proof. The lower sum bound gives c>0 for positive width and controls c in both overlap estimates. The squared-width identity supplies those estimates and the leading-coefficient relation bn=(4wUV)². The ratio sign establishes j>0 and controls the sign in the linear coefficient at positive width. Reciprocity eliminates the ratio from the leading coefficient. These are sufficient scalar conditions with the stated proof roles. The examples identify failures of the derived overlap bounds, and the reciprocity example below gives a failure of the full conclusion.

**Theorem 1.2 (The literal four-lane deficit equation has at most two scales).**

Lean statement: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale.physicalResidual_atMostTwo`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale.physicalResidual_atMostTwo` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over the same ordered field, assume 0≤U<1, 0≤V, 1/4≤Q≤P, (P−Q)²=(1−U)(1−V), r>0 and rj=1. The order Q≤P gives w=P−Q≥0, and (P+Q)−(P−Q)=2Q≥1/2 gives z≥w+1/2. For any k₁,k₂,k₃ in the field, three zeros of the literal residual imply k₁=k₂ or k₁=k₃ or k₂=k₃. Three distinct roots would force a polynomial of degree at most two to be zero by Mathlib's polynomial evaluation bound, including when its degree drops. Projecting coefficients contradicts the nonvanishing theorem.

The scalar boundary includes U=V=0, P=5/4, Q=1/4, r=j=1 with positive width and equality in the lower sum bound. At V=1 and P=Q=1/4 with r=j=1, the literal residual is (3/2)k for U=1/2 and is 3 for U=0, exhibiting the linear and constant cases. The earlier strict scalar hypotheses and the original chart hypotheses imply the nonstrict scalar bounds directly.

The exact scalar bound is attained over the rationals by U=V=3/4, P=5/8, Q=3/8, r=j=1, with distinct positive roots 16/21 and 48/17. The three residual equations restrict each input to a root. In this example the residual at 0 is −9/16, so allowing 0 in place of any required zero gives three distinct inputs. With reciprocity dropped, U=V=P=3/4, Q=1/2 and r=j=1/9 yield a zero polynomial even though the other overlap and sign hypotheses hold. The roots 0,1,2 then violate the two-root bound.

## Conditional real twist bound

In the actual double-swap chart the conjugate pairs and cross overlaps must come from the admissible source-phase and intensity match. The original physical hypotheses are 1/4<U,V<1, 1/4<Q<P, (P−Q)²=(1−U)(1−V), r,j>0 and rj=1. Under these hypotheses and the written Gram and spinor transport, the literal deficits obey the preceding equations for the real determinant-one positive-definite companion form. The fixed positive ratio then permits at most two positive scales k=uv. At fixed k and r, the positive u,v are unique since u²=rk and v²=jk.

At such fixed intensities the written real-symmetric affine line of candidate forms has a nonzero symmetric direction with entries x,y,z, orthogonal to a positive-definite intensity with entries a,b,c in the convention ax+2by+cz=0, a>0 and ac−b²>0. Nonzero direction and a>0 imply y≠0 or z≠0. Then a²(xz−y²)=−((ay+bz)²+(ac−b²)z²). If z≠0 the second term inside the parentheses is positive. If z=0, y≠0 makes the first positive. Therefore xz−y²<0. Positive definiteness and a nonzero direction give the strict sign, and orthogonality gives the completed square.

The determinant-one condition on the affine line has quadratic leading coefficient xz−y²<0. It can hold at at most two real line parameters, by the same degree bound. Conditional on the written chart transport and affine-line assembly, at most four determinant-one real SPD twists survive per fixed positive ratio. These scalar results leave the full source-to-chart Gram and spinor bridge and the final affine-line assembly written. The free intensity ratio, remaining oriented source matching, stationary tester conditions, and general RT remain open.

## References

- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale.physicalResidual_atMostTwo`
- Truth anchor: `D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale.physicalScalePolynomial`
