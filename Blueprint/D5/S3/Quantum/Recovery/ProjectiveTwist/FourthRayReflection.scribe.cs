using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.ProjectiveTwist;

internal sealed class FourthRayReflectionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fourth-ray intensity and the exact two-sheet ambiguity",
        H("The fourth-ray intensity and the exact two-sheet ambiguity"), Blocks(
            Paragraph(Text("For rays u and v with column matrix U and metric H, apply Cauchy–Binet to the square products in U†HU. The determinant equals det(H) times the squared modulus of det(U). Expanding the two-by-two Hermitian determinant gives the product of the two intensities minus the squared overlap. This provides the magnitude identity for every pair on the same frame.")),
            Describe.Lean(DescribeId.Create("rt-fourth-ray-intensity-reachability"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.exact_fourth_intensity_fiber"),
                H("One literal fourth ray gives an exact feasibility test"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The three physical anchors are the two basis rays and their sum. Their intensities fix the real metric coordinate and the prescribed determinant fixes the squared imaginary coordinate. Off the real projective pencil, the fourth intensity reconstructs the signed imaginary coordinate, so its square need only match the determinant residual. On the pencil, the fourth intensity is independent of the sign and feasibility requires exactly the baseline value and a nonnegative residual. This includes zero residual and empty fibers. The separate positive-metric condition is a positive first diagonal and a positive determinant."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("rt-fourth-ray-full-metric-agreement"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.compare_physical_grams"),
                H("Off-pencil intensity or one oriented anchor cycle suffices for full metric agreement"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For two metrics on the same coherent source frame, assume common diagonals and determinant and equal sum-ray and fourth-ray intensities. Full metric agreement follows if the fourth ray lies off the real pencil, or if the determinant is nonzero and the imaginary anchor cycles agree. On a source frame contained in the real pencil the distinct reflected sheets have equal intensities and squared edge magnitudes."))), DescribeRole.Theorem),
            new DocumentBlock.Section(H("Exact signed feasibility for three anchors"), Blocks(
                Paragraph(Text(
                    "Wenlin Zhang (AlyciaBHZ) gives the exact feasibility and uniqueness test for a prescribed unnormalized signed three-anchor signature, together with a separate positivity implication. "
                    + "The source is `OrientedTriangle` in #41965. "
                    + "[Original registration](https://github.com/the-omega-institute/trureturing/issues/39256#issuecomment-7536048458) "
                    + "· [Original Lean statements and proofs](https://github.com/the-omega-institute/trureturing/blob/4ca36175992de31fdce063021122a6669d29b060/D5/S3/Quantum/Recovery/ProjectiveTwist/OrientedAnchorFeasibility.lean) "
                    + "· [Original freeze record](https://github.com/the-omega-institute/trureturing/blob/4ca36175992de31fdce063021122a6669d29b060/Golden/Frozen/state/D5/S3/Quantum/Recovery/ProjectiveTwist/OrientedAnchorFeasibility.lean.json) "
                    + "· [Source PR](https://github.com/the-omega-institute/trureturing/pull/41965)")),
                new DocumentBlock.Section(H("The signed chart and its cycle identities"), Blocks(
                    Paragraph(Text(
                        "Use the fixed frame e₁, e₂, e₁+e₂. Over ℝ the Hermitian matrix has rows (a, x + iy) and (x − iy, b), with determinant D(a,b,x,y) = ab − x² − y². "
                        + "The directed cycle e₁ → e₂ → e₁+e₂ → e₁ has overlaps x + iy, b + x − iy and a + x − iy, in that order. "
                        + "Writing C for their product, its two components are Re(C) = x(a+x)(b+x) + y²(a+b+x) and "
                        + "Im(C) = y((a+x)(b+x) − y²) − xy(a+b+2x) = D(a,b,x,y)y. "
                        + "The overlap and product expansions use `FourthRayReflection.metric` and `anchorCycle`, with the signed determinant identity given by `FourthRayReflection.anchor_orientation`. "
                        + "The scalar cycle identities use only `Field R`. The feasibility test and positivity implication assume `Field R`, `LinearOrder R` and `IsStrictOrderedRing R`. "
                        + "[Fixed-chart cycle and orientation](https://github.com/the-omega-institute/trureturing/blob/47c93c71386f1c9ca80eb22dd7dc9c7fb3576889/D5/S3/Quantum/Recovery/ProjectiveTwist/FourthRayReflection.lean#L86-L96)")),
                    Paragraph(Text(
                        "The seven equations for a witness (x,y) are c = a+b+2x, d = D(a,b,x,y), r = x²+y², s = (b+x)²+y², t = (a+x)²+y², u = Re(C) and v = Im(C). "
                        + "Here c is the sum-ray intensity, r, s and t are the squared magnitudes in directed-edge order, and u and v are the scalar cycle components just defined. "
                        + "Polynomial expansion gives 2 Re(C) = a((b+x)²+y²) + b((a+x)²+y²) + (a+b+2x)(x²+y²) − ab(a+b+2x). "
                        + "In the realized signature this is 2 Re(C) = as + bt + cr − abc, the rank-two Gram determinant relation.")))),
                new DocumentBlock.Section(H("The three residual tests"), Blocks(
                    Paragraph(Text(
                        "Let a,b,c,d,r,s,t,u,v be prescribed in R with d > 0, r = ab − d and 2u = as + bt + cr − abc. "
                        + "Set X = (c−a−b)/2 and Y = v/d, using no square-root extraction. A witness to all seven equations exists if and only if "
                        + "d = D(a,b,X,Y), s = (b+X)²+Y² and t = (a+X)²+Y². "
                        + "The sum and signed cycle equations force x = X and dy = v, so d > 0 gives y = Y. "
                        + "Substitution gives all three necessary residual equalities. This uniqueness uses only d > 0 and the witness equations.")),
                    Paragraph(Text(
                        "Conversely, the determinant residual gives X²+Y² < ab. Apply `RT.PivotDisk.line_disk_independent` to the lines 2x = c−a−b and dy = v, "
                        + "with coefficient rows (2,0) and (0,d), radius ab and nonzero minor 2d. "
                        + "Scaling the disk inequality by (2d)² gives the required (d(c−a−b))² + (2v)² < (2d)²ab. "
                        + "The resulting witness is (X,Y) by cancellation. The three residuals supply d, s and t. The premise r = ab − d restores r, "
                        + "the two line equations give c and the signed v = Dy, and the real-cycle identity with the prescribed rank-two relation gives u. "
                        + "[Independent lines in the disk](https://github.com/the-omega-institute/trureturing/blob/47c93c71386f1c9ca80eb22dd7dc9c7fb3576889/D5/S3/Quantum/Recovery/ProjectiveTwist/PivotDisk.lean#L131-L157)")),
                    Paragraph(Text(
                        "Reflection y ↦ −y preserves D, c, the three squared magnitudes and Re(C), and negates Im(C). Reversing the directed cycle also negates its imaginary part. "
                        + "The reflected signature with v replaced by −v therefore has candidate (X,−Y). At v = 0 the two candidates coincide at Y = 0. "
                        + "Zero overlaps are allowed in the seven equations. The test requires d > 0, which excludes the singular chart d = 0.")))),
                new DocumentBlock.Section(H("Positivity and physical scope"), Blocks(
                    Paragraph(Text(
                        "Separately, for a,b,x,y in R with a > 0 and D(a,b,x,y) > 0, every p,q,m,n in R satisfying p ≠ 0 ∨ q ≠ 0 ∨ m ≠ 0 ∨ n ≠ 0 has "
                        + "Q = a(p²+q²) + b(m²+n²) + 2(p(xm−yn) + q(xn+ym)) > 0. "
                        + "Over ℝ these are the coordinates of the complex spinor (p+iq, m+in). The square expansion writes "
                        + "Q = a((p+(xm−yn)/a)² + (q+(xn+ym)/a)²) + (D/a)(m²+n²). "
                        + "If the second component is nonzero, the last term is positive. If it vanishes, the first term is a(p²+q²) > 0. "
                        + "Equivalently, apply `RT.PivotDisk.positive_iff` to the same diagonals and off-diagonal coordinates using x²+y² < ab. "
                        + "The first-diagonal assumption belongs to this positivity implication. "
                        + "[Quadratic form and positivity criterion](https://github.com/the-omega-institute/trureturing/blob/47c93c71386f1c9ca80eb22dd7dc9c7fb3576889/D5/S3/Quantum/Recovery/ProjectiveTwist/PivotDisk.lean#L17-L62)")),
                    Paragraph(Text(
                        "The calculation starts in a supplied coherent chart. A physical application still requires construction of the e₁, e₂, e₁+e₂ frame from the actual distinct nonzero source rays, "
                        + "realization of the raw source metric and product Gram data, and transport of the raw frame, metric and oriented cycle into this chart. "
                        + "A separate gauge reconstruction also requires its normalization and nonzero-edge hypotheses. "
                        + "Fourth-anchor data and compatibility, stationarity and general RT remain open at this scope.")))))))));
}
