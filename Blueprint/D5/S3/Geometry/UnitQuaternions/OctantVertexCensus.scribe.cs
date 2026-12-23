using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions;

internal sealed class OctantVertexCensusDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Geometry/UnitQuaternions/OctantVertexCensus.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The octant edge-sum subdivision has a closed vertex count, primitive coordinates and rigid positive-ray representatives.",
        H("Vertex count in the octant edge-sum subdivision"),
        Blocks(
            Paragraph(Text("The initial ordered triangle is the coordinate octant with "
                + "vertices (1,0,0), (0,1,0) and (0,0,1). The subdivision retains "
                + "the integer triples at each stage. The depth-three mesh underlies the "
                + "coefficient-field calculation for Appendix G.8 of Omega Unification. "
                + "https://github.com/the-omega-institute/trureturing-requests/issues/1385#issuecomment-7395777036")),
            Describe.Lean(
                DescribeId.Create("octant-iterated-faces"),
                DeclarationHandle.Create(Module + "faces"),
                H("Ordered subdivision"),
                StatementSource.FromAuthor(Disp(new Formula.Aligned([
                    Equal(Call("F", Num(0), TFace), Seq(OpenBracket, TFace, CloseBracket)),
                    Equal(Call("F", Add(N, Num(1)), TFace), Call("flatMap", F.Id("split"), Faces))
                ]))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every natural depth n and ordered triangle t, "
                    + "F(n,t) is the list of its leaves. The production split replaces "
                    + "each triangle (a,b,c) in order by (a,p,r), (p,b,q), (r,q,c) "
                    + "and (p,q,r), where p=a+b, q=b+c and r=c+a. The operation flatMap "
                    + "applies the split to each leaf and concatenates the four-child lists."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octant-iterated-vertices"),
                DeclarationHandle.Create(Module + "verticesAtDepth"),
                H("Actual integer vertices"),
                StatementSource.FromAuthor(Disp(Equal(Vertices(N),
                    Call("vertexSet", Call("F", N, F.Id("root")))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At each natural depth n, collect the three ordered "
                    + "vertices of every face of F(n,root) and deduplicate triples by "
                    + "equality. The resulting finite set is V(n)."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octant-positive-ray-relation"),
                DeclarationHandle.Create(Module + "SamePositiveRay"),
                H("Positive proportionality"),
                StatementSource.FromAuthor(Disp(Seq(Ray, Sp, Iff, Sp, Exists, Sp,
                    F.Id("k"), Comma, Sp, F.Id("l"), Sp, InMacro, Sp, Naturals, Comma, Sp,
                    Num(0), Lt, F.Id("k"), Sp, Land, Sp, Num(0), Lt, F.Id("l"), Sp, Land, Sp,
                    Equal(Multiply(F.Id("k"), U), Multiply(F.Id("l"), W))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For nonnegative integer triples u and v, R(u,v) means that "
                    + "positive integer multipliers k and l give equal triples. For "
                    + "the nonzero subdivision vertices this is equality of positive rays."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("octant-all-depth-face-length"),
                DeclarationHandle.Create(Module + "faces_length"),
                H("Face count"),
                StatementSource.FromAuthor(Disp(Seq(Forall, Sp, N, Sp, InMacro, Sp,
                    Naturals, Comma, Sp, TFace, Colon, Sp, F.Id("Triangle"), Comma, Sp,
                    Equal(Call("length", Faces), new Formula.Power(Num(4), N))))),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The list starts with one face at depth zero. "
                    + "Every split contributes four faces, giving four to the power n "
                    + "for every starting triangle. At depth three and the coordinate "
                    + "root, this is the production frame of 64 ordered faces."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octant-all-depth-vertex-count"),
                DeclarationHandle.Create(Module + "verticesAtDepth_card"),
                H("Vertex census"),
                StatementSource.FromAuthor(Disp(Seq(Forall, Sp, N, Sp, InMacro, Sp,
                    Naturals, Comma, Sp, Equal(Call("card", Vertices(N)),
                    Seq(Frac, Grp(Multiply(Add(TwoPower, Num(1)), Add(TwoPower, Num(2)))),
                        Grp(Num(2))))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The four children are injective linear images of the "
                        + "depth-n mesh, described by one dominant coordinate in each corner "
                        + "and the three triangle inequalities in the center. Distinct corner "
                        + "children meet in their common midpoint. Where a corner meets the "
                        + "center, both subdivisions use the same integer sums along the edge, "
                        + "so the overlap is exactly the shared edge subdivision.")),
                    Paragraph(Text("Each edge has two to the power n plus one vertices, and "
                        + "the three edges meet at their endpoints. The overlap of the center "
                        + "with the union of the corners thus has three times two to the power n "
                        + "vertices. The four child counts overcount by that number and the "
                        + "three corner midpoints. The resulting recurrence with three initial "
                        + "vertices gives the displayed formula.")),
                    Paragraph(Text("At depth three, deduplicating the vertex list of the "
                        + "production frame gives the same set V(3). The two factors in the "
                        + "numerator are then 9 and 10, yielding the 45 integer triples "
                        + "in the book's frame."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("octant-all-depth-vertex-primitivity"),
                DeclarationHandle.Create(Module + "verticesAtDepth_primitive"),
                H("Primitive vertices at every depth"),
                StatementSource.FromAuthor(Disp(Seq(Forall, Sp, N, Sp, InMacro, Sp,
                    Naturals, Comma, Sp, W, Colon, Sp, F.Id("Vertex"), Comma, Sp,
                    W, Sp, InMacro, Sp, Vertices(N), Sp, Rightarrow, Sp,
                    Forall, Sp, D, Sp, InMacro, Sp, Naturals, Comma, Sp,
                    Divides(D, Call("x", W)), Sp, Rightarrow, Sp,
                    Divides(D, Call("y", W)), Sp, Rightarrow, Sp,
                    Divides(D, Call("z", W)), Sp, Rightarrow, Sp, Equal(D, Num(1))))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a vertex v, write x(v), y(v) and z(v) for its three "
                        + "coordinates. The coordinate unit vectors have no common prime "
                        + "divisor and contain both an even coordinate and an odd coordinate. "
                        + "The proof preserves both properties through the four child maps. "
                        + "Any natural divisor other than one has a prime divisor, which "
                        + "would then divide all three coordinates.")),
                    Paragraph(Text("The three corner maps are unimodular. Each adds the "
                        + "other two coordinates to one coordinate and leaves those two "
                        + "unchanged. Subtraction recovers the original triple, so a prime "
                        + "dividing the three output coordinates would also divide all "
                        + "three input coordinates. If the unchanged pair has equal parity, "
                        + "its sum is even and the changed coordinate keeps its parity. "
                        + "If the pair has different parities, the output already contains both.")),
                    Paragraph(Text("The central map sends (x,y,z) to (x+z,x+y,y+z). "
                        + "Adding two output coordinates and subtracting the third recovers "
                        + "twice one input coordinate. An odd common prime divisor would "
                        + "therefore divide each input coordinate. Mixed input parity "
                        + "gives an even pair sum from the matching parities and odd pair "
                        + "sums from the differing parities. This preserves mixed parity "
                        + "and rules out two as a common divisor. "
                        + "https://github.com/the-omega-institute/trureturing/issues/39344#issuecomment-7400859755"))),
                DescribeRole.Theorem),
            Paragraph(Text("In the Section 30.11 subdivision lab of Omega Unification, "
                + "the raw vertex count uses the distinct integer triples, and the "
                + "primitive count applies a coordinate-gcd-equals-one filter to that list. "
                + "The three-coordinate gcd divides all three coordinates, and every common "
                + "divisor divides that gcd. Thus the displayed common-divisor condition "
                + "is equivalent to the gcd being one. At every depth the filtered set "
                + "equals V(n), so the raw and primitive counts agree, with "
                + "(2^n+1)(2^n+2)/2 distinct triples at depth n and 45 at depth three. "
                + "https://github.com/the-omega-institute/trureturing-books/blob/6b00bf5edbd2b203630f1a3a782369e8b0c23cac/books/quantum-geometry/viz/octant-lmax-three-prime-gap-throat-sandbox/main.js#L241-L259")),
            Describe.Lean(
                DescribeId.Create("octant-across-depth-ray-rigidity"),
                DeclarationHandle.Create(Module + "positive_ray_representative_unique"),
                H("Unique ray representatives across depths"),
                StatementSource.FromAuthor(Disp(Seq(Forall, Sp, M, Comma, Sp, N, Sp,
                    InMacro, Sp, Naturals, Comma, Sp, U, Comma, Sp, W, Colon, Sp,
                    F.Id("Vertex"), Comma, Sp, U, Sp, InMacro, Sp, Vertices(M), Sp,
                    Rightarrow, Sp, W, Sp, InMacro, Sp, Vertices(N), Sp, Rightarrow, Sp,
                    Ray, Sp, Rightarrow, Sp, Equal(U, W)))),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("At a common depth, compare the child cones containing "
                        + "the two triples. Within one child, the injective linear map "
                        + "pulls positive proportionality back to the preceding depth. "
                        + "Across two corners, the common ray is the shared midpoint ray. "
                        + "On a corner and central boundary, the exact edge gluing moves "
                        + "the corner representative into the central child, where the "
                        + "induction applies. Positive multipliers permit cancellation and "
                        + "preserve the cone conditions.")),
                    Paragraph(Text("Every vertex remains in later subdivisions because "
                        + "some corner child retains it. Both representatives therefore "
                        + "occur at the larger of their two depths, where the same-depth "
                        + "argument proves equality."))),
                DescribeRole.Theorem))));

    private static Formula D => F.Id("d");
    private static Formula Divides(Formula divisor, Formula value) => Seq(divisor, Sp, Mid, Sp, value);
    private static Formula M => F.Id("m");
    private static Formula N => F.Id("n");
    private static Formula TFace => F.Id("t");
    private static Formula U => F.Id("u");
    private static Formula W => F.Id("v");
    private static Formula Naturals => Seq(Mathbb, Grp(F.Id("N")));
    private static Formula Faces => Call("F", N, TFace);
    private static Formula Vertices(Formula depth) => Call("V", depth);
    private static Formula Ray => Call("R", U, W);
    private static Formula TwoPower => new Formula.Power(Num(2), N);
}
