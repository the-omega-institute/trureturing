using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class DoubleSwapScaleDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Double-swap reflection: exact signal and nonzero scale polynomial",
        H("Double-swap reflection: exact signal and nonzero scale polynomial"), Blocks(
            new DocumentBlock.Section(H("The four coherent deficits"), Blocks(
                Paragraph(Text("Wenlin Zhang (AlyciaBHZ) derived the four-deficit identity and fixed-ratio filter in source commit a944cc88fc7f58464ed10ec36bf582d106d3d403, with the physical transport described in #39256 and #41699. The author's reported exact replay comprised 5,040 literal Gram deficit checks and 2,520 coherent-phase checks.")),
                Paragraph(Text("For actual conjugate phase pairs c+is, c−is and d+it, d−it, put c²+s²=d²+t²=1 and γ=2δ(1−δ). The four reduced observations are A=2γs², B=2γt², X=γ(1−cd−st), and Y=γ(1−cd+st). Direct polynomial normalization gives (Y−X)²=AB over a field, even without the unit-circle equalities. With both unit-circle equalities, the gap G=2(X+Y)−A−B is 2γ(c−d)² and γG=2XY. If γ>0 and c≠d, G>0 and γ=2XY/G. Four distinct phases imply c≠d because c=d would give s²=t² and hence s=t or s=−t, identifying two of the phases.")),
                Paragraph(Text("The circle equations justify both factorizations. A zero signal or coincident centers can make G zero, so division requires G≠0, supplied by positivity under the stated physical premises. For real c,d,s,t and 0<δ<1/4 the physical signal is positive. Algebraically, for any two elements δ, ε of a linearly ordered field with δ<1/4 and ε<1/4, equality 2δ(1−δ)=2ε(1−ε) gives (δ−ε)(1−δ−ε)=0. The second factor is positive, proving branch uniqueness. The two bounds select the same branch of the quadratic. For example δ=1/8 and ε=7/8 give the same signal.")))),
            new DocumentBlock.Section(H("Fixed-ratio intensity split"), Blocks(
                Paragraph(Text("For a fixed positive ratio r=u/v with reciprocal j=v/u, take k=uv>0, so u²=rk and v²=jk. The determinant-one companion deficit of a squared source overlap s is D(s,ρ)=1−4s²(1−(1−s)ρ), where ρ is the inverse product of the two source intensities. The literal residual is (D(Q,k)−D(P,k))²−D(U,rk)D(V,jk). The four-deficit identity makes its vanishing necessary in the actual matched chart.")),
                Paragraph(Text("Let U,V be the two reflection-pair squared overlaps and P,Q the cross overlaps. Write z=P+Q and w=P−Q, a=1−4U², m=1−4V², b=4U²(1−U), n=4V²(1−V), c=4wz, and d=w(3z²+w²−4z). Over a field, substituting u²=rk and v²=jk gives (c+dk)²−(a+bu²)(m+nv²)=(d²−brnj)k²+(2cd−anj−brm)k+c²−am. Expanding the literal deficits gives exactly this same quadratic.")))),
            Describe.Lean(DescribeId.Create("double-swap-nonzero-scale"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale.physicalScalePolynomial"),
                H("The scale polynomial cannot vanish identically"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Over any field with a linear order and compatible strict ordered-ring structure, assume 0≤U<1, 0≤V, w≥0, z≥w+1/2, w²=(1−U)(1−V), r>0 and rj=1. With the six quantities above, the three coefficients d²−brnj, 2cd−anj−brm and c²−am cannot all vanish.")),
                    Paragraph(Text("At w=0 the width identity and 1−U>0 give V=1. Then c=d=n=0 and m=−3. If U>0, b>0 and the linear coefficient is 3br>0. If U=0, a=1 and the constant coefficient is 3. These cases handle the collapsed width, including U=0.")),
                    Paragraph(Text("For w>0, positivity of j follows from r>0 and rj=1. Because w²>0 and 1−U>0, the width identity implies 1−V>0. Since z≥w+1/2, c>0, and the equality c²=am forces am>0. If a,m were positive, U,V<1/2 and the width identity would give w>1/2. The lower bound on z gives c²>1, while a,m≤1 by nonnegativity of the squares give am≤1. Consequently a,m<0 and U,V>1/2. If UV≤1/3 then U,V≤2/3, whence w≥1/3, z≥5/6, c≥10/9 and −a,−m≤7/9. Since (10/9)²>(7/9)², this contradicts c²=am, proving UV>1/3.")),
                    Paragraph(Text("Now b,n>0. Vanishing of the linear coefficient forces d<0 since c>0, a,m<0 and r,j>0. The quadratic coefficient and reciprocity give d²=bn=(4wUV)² by the width identity. Since 4wUV>0, d=−4wUV. Dividing by w yields 3z²+w²−4z+4UV=0. Yet the left side equals 3(z−2/3)²+w²+4(UV−1/3)>0.")),
                    Paragraph(Text("The nonnegative bounds on U,V set the scalar overlap domain and give 1+2U,1+2V>0 in the sign argument. The upper bound U<1 makes 1−U positive and, with the width identity, determines V=1 at zero width or V<1 at positive width. For example (U,V,w)=(1/2,1,0) satisfies the width identity and U<1 with V=1, and (3/2,3/2,1/2) satisfies the width identity at positive width with V>1 when the upper bound on U is absent. Nonnegative width orders the cross overlaps and selects the two cases of the proof. The lower sum bound gives c>0 for positive width and controls c in both overlap estimates. The squared-width identity supplies those estimates and the leading-coefficient relation bn=(4wUV)². The ratio sign establishes j>0 and controls the sign in the linear coefficient at positive width. Reciprocity eliminates the ratio from the leading coefficient. These are sufficient scalar conditions with the stated proof roles. The examples identify failures of the derived overlap bounds, and the reciprocity example below gives a failure of the full conclusion."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("double-swap-scale"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapScale.physicalResidual_atMostTwo"),
                H("The literal four-lane deficit equation has at most two scales"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("Over the same ordered field, assume 0≤U<1, 0≤V, 1/4≤Q≤P, (P−Q)²=(1−U)(1−V), r>0 and rj=1. The order Q≤P gives w=P−Q≥0, and (P+Q)−(P−Q)=2Q≥1/2 gives z≥w+1/2. For any k₁,k₂,k₃ in the field, three zeros of the literal residual imply k₁=k₂ or k₁=k₃ or k₂=k₃. Three distinct roots would force a polynomial of degree at most two to be zero by Mathlib's polynomial evaluation bound, including when its degree drops. Projecting coefficients contradicts the nonvanishing theorem.")),
                    Paragraph(Text("The scalar boundary includes U=V=0, P=5/4, Q=1/4, r=j=1 with positive width and equality in the lower sum bound. At V=1 and P=Q=1/4 with r=j=1, the literal residual is (3/2)k for U=1/2 and is 3 for U=0, exhibiting the linear and constant cases. The earlier strict scalar hypotheses and the original chart hypotheses imply the nonstrict scalar bounds directly.")),
                    Paragraph(Text("The exact scalar bound is attained over the rationals by U=V=3/4, P=5/8, Q=3/8, r=j=1, with distinct positive roots 16/21 and 48/17. The three residual equations restrict each input to a root. In this example the residual at 0 is −9/16, so allowing 0 in place of any required zero gives three distinct inputs. With reciprocity dropped, U=V=P=3/4, Q=1/2 and r=j=1/9 yield a zero polynomial even though the other overlap and sign hypotheses hold. The roots 0,1,2 then violate the two-root bound."))), DescribeRole.Theorem),
            new DocumentBlock.Section(H("Conditional real twist bound"), Blocks(
                Paragraph(Text("In the actual double-swap chart the conjugate pairs and cross overlaps must come from the admissible source-phase and intensity match. The original physical hypotheses are 1/4<U,V<1, 1/4<Q<P, (P−Q)²=(1−U)(1−V), r,j>0 and rj=1. Under these hypotheses and the written Gram and spinor transport, the literal deficits obey the preceding equations for the real determinant-one positive-definite companion form. The fixed positive ratio then permits at most two positive scales k=uv. At fixed k and r, the positive u,v are unique since u²=rk and v²=jk.")),
                Paragraph(Text("At such fixed intensities the written real-symmetric affine line of candidate forms has a nonzero symmetric direction with entries x,y,z, orthogonal to a positive-definite intensity with entries a,b,c in the convention ax+2by+cz=0, a>0 and ac−b²>0. Nonzero direction and a>0 imply y≠0 or z≠0. Then a²(xz−y²)=−((ay+bz)²+(ac−b²)z²). If z≠0 the second term inside the parentheses is positive. If z=0, y≠0 makes the first positive. Therefore xz−y²<0. Positive definiteness and a nonzero direction give the strict sign, and orthogonality gives the completed square.")),
                Paragraph(Text("The determinant-one condition on the affine line has quadratic leading coefficient xz−y²<0. It can hold at at most two real line parameters, by the same degree bound. Conditional on the written chart transport and affine-line assembly, at most four determinant-one real SPD twists survive per fixed positive ratio. These scalar results leave the full source-to-chart Gram and spinor bridge and the final affine-line assembly written. The free intensity ratio with varying error, remaining oriented source matching, stationary tester conditions, and general RT remain open.")))),
            new DocumentBlock.Section(H("Fixed signal with unequal within-pair overlaps"), Blocks(
                Paragraph(Text("Wenlin Zhang (AlyciaBHZ) derived the eliminated quartic and the ordered intensity-pair bound at a fixed signal. " +
                    "[Original submission](https://github.com/the-omega-institute/trureturing/pull/41755), " +
                    "[original registration](https://github.com/the-omega-institute/trureturing/issues/39256#issuecomment-7514246205), " +
                    "[registered recovery](https://github.com/the-omega-institute/trureturing/issues/39256#issuecomment-7864042290), " +
                    "[source commit](https://github.com/the-omega-institute/trureturing/blob/1217036fa83a2a5c81510e4bf7abd5fd3ef1048f/D5/S3/Quantum/Recovery/ProjectiveTwist/DoubleSwapFixedError.lean) and " +
                    "[deposited head](https://github.com/the-omega-institute/trureturing/commit/67c13dd1ea749bf45e58982722ea2a7e6f84de1e).")),
                Paragraph(Text("Let U,V be the within-pair squared overlaps and P,Q the ordered cross squared overlaps. " +
                    "Put a(s)=1−4s², b(s)=4s²(1−s), and L(s,k)=a(s)+b(s)k, the literal deficit D(s,k) above. " +
                    "Write k=uv, A=L(U,u²), B=L(V,v²), X=L(P,k), and Y=L(Q,k). " +
                    "In the actual chart g=γ=2δ(1−δ) for fixed proposed error 0<δ<1/4. The observations A,B,X,Y " +
                    "are the four coherent deficits above for the same phase pairs. Their necessary equations are " +
                    "g(2(X+Y)−A−B)=2XY and (Y−X)²=AB. Over any field with g≠0 they give the candidate equations " +
                    "A+B=S(k) and AB=H(k), where S(k)=2(L(P,k)+L(Q,k))−(2/g)L(P,k)L(Q,k) and H(k)=(L(Q,k)−L(P,k))². " +
                    "The definition of S uses Lean's totalized field division, with 2/0=0. " +
                    "The scalar arguments below that assume g>0 allow every positive g.")),
                Paragraph(Text("Write d=a(U)−a(V), N=b(U)b(V)k²−H+a(U)S−a(U)a(V), and E=N²−dSN+d²H. " +
                    "At a candidate product k=uv, b(U)b(V)k²=(A−a(U))(B−a(V)). Inserting the two candidate equations gives " +
                    "N(k)=dA and E(k)=d²(A²−(A+B)A+AB)=0. This root inclusion uses just the candidate equations in a field. " +
                    "The implication holds for all d and g, including d=0 or g=0. " +
                    "The degree bounds in k for L(s,k), S, H, N and E are respectively 1, 2, 2, 2 and 4, including all degree drops.")),
                Paragraph(Text("In a linearly ordered field, assume g>0 and 0<Q<P<1. The slopes b(P),b(Q) are positive. " +
                    "For 0<s<1 the zero ℓ(s)=−a(s)/b(s) is 3/(4(1−s))−1/(4s)−1/(4s²). Each of its three terms " +
                    "is strictly increasing there, so ℓ(Q)<ℓ(P). Choose t=min((ℓ(P)−ℓ(Q))/2,g/b(Q)) and k*=ℓ(Q)+t. " +
                    "Then t>0, X=L(P,k*)<0 and 0<Y=L(Q,k*)≤g. Substitution gives " +
                    "S(k*)²−4H(k*)=4XY(2g−X)(2g−Y)/g²<0. This witness uses no conditions on U,V and can lie " +
                    "outside the physical positive-scale domain.")),
                Paragraph(Text("If U,V>0 and U≠V, then d=−4(U−V)(U+V)≠0. If E were zero, at k* the equality " +
                    "(2N−dS)²=d²(S²−4H) would contradict the nonnegative square. Thus E is nonzero under " +
                    "U,V>0, U≠V, g>0 and 0<Q<P<1. Mathlib's Polynomial.mem_roots and Polynomial.card_roots' " +
                    "put all candidate products in the finite set of roots of E, with cardinality at most four. " +
                    "The set bounds candidate products of either sign and includes empty candidate families.")),
                Paragraph(Text("For two candidate pairs (u,v),(u′,v′) with the same product, suppose 0<U<1, V>0, " +
                    "U≠V and u,u′>0. Both values of A satisfy dA=N(k), so their equality and b(U)>0 give u²=(u′)². " +
                    "Positivity gives u=u′ and cancellation in the product gives v=v′. This uses no sign condition on " +
                    "v or v′ and no conditions on g,P,Q. With the additional root-bound hypotheses g>0 and 0<Q<P<1, " +
                    "the image of any finite set of positive ordered candidate pairs under (u,v)↦uv has the same " +
                    "cardinality by Finset.card_image_of_injOn and lies in the root set. Hence there are at most four " +
                    "positive ordered pairs, allowing a different r=u/v for each pair.")),
                Paragraph(Text("Zhang reported exact rational replays of 1,066 reflection-source sign witnesses, " +
                    "639 fifth-difference degree checks and 213 unspecialized identity checks. Those counts are attributed " +
                    "to the original submission. Its source payload does not include the replay inputs or programs.")),
                Paragraph(Text("For the conditional physical bound fix the source and chart labelling and the proposed " +
                    "subquarter error. Require the actual reflection-pair and intensity match with four distinct coherent phases, " +
                    "1/4<U,V<1, U≠V, 1/4<Q<P<1, and (P−Q)²=(1−U)(1−V). The written Gram and spinor transport " +
                    "must send each such twist to the same literal deficit equations with positive u,v. For each ordered pair " +
                    "require the real-symmetric affine-line assembly above. Its nonzero direction and the positive-definite " +
                    "intensity give negative quadratic coefficient for the determinant-one equation. Thus each of at most four " +
                    "ordered pairs contributes at most two real parameters, giving at most eight determinant-one real symmetric " +
                    "positive-definite twists before oriented matching and stationarity, conditional on that transport and line. " +
                    "Equal within-pair overlaps, variable error, the separate phase converse, full physical realization and general RT remain open in this scope.")))))));
}
