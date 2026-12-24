using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry;

internal sealed class FrasserFlagConnectivityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/frasser2026flagexpansion");
    private static readonly Formula Points = F.Id("P");
    private static readonly Formula BlocksType = F.Id("B");
    private static readonly Formula Incidence = F.Id("I");
    private static readonly Formula BlockSize = F.Id("k");
    private static readonly Formula CloneCount = F.Id("K");
    private static readonly Formula Naturals = Seq(Mathbb, Grp(F.Id("N")));
    private static readonly Formula Point = F.Id("p");
    private static readonly Formula OtherPoint = F.Id("q");
    private static readonly Formula ThirdPoint = F.Id("r");
    private static readonly Formula Block = F.Id("b");
    private static readonly Formula Sizes = Binder(Seq(CloneCount, Sp, BlockSize), Naturals);
    private static readonly Formula Graph = Call("graph", Incidence, CloneCount);
    private static readonly Formula Kappa = Equal(Call("vertexConnectivity", Graph), BlockSize);
    private static readonly Formula Girth = Equal(Call("girth", Graph), D(3));
    private static readonly Formula PositiveK = new Formula.Relation(D(0), FormulaRelationOperator.LessThan, CloneCount);
    private static readonly Formula UniqueJoin = Call("UniqueJoiningBlock", Incidence);
    private static readonly Formula PencilSize = ForEach(Point, Points,
        Equal(Card(Call("Pencil", Incidence, Point)), BlockSize));
    private static readonly Formula BlockCard = Card(Call("Block", Incidence, Block));
    private static readonly Formula ExactBlockSize = ForEach(Block, BlocksType, Equal(BlockCard, BlockSize));
    private static readonly Formula BlockPoints = Seq(OpenBrace, Point, Sp, Colon, Sp, Points, Sp, Mid, Sp,
        Call("I", Point, Block), CloseBrace);
    private static readonly Formula EdgeThresholds = Seq(
        OpenBrace, F.Id("n"), Sp, Colon, Sp, Naturals, Sp, Mid, Sp,
        Call("IsEdgeConnected", Graph, F.Id("n")), CloseBrace);
    private static readonly Formula Lambda = Call("IsGreatest", EdgeThresholds, Call("min",
        Seq(BlockSize, Sp, Plus, Sp, CloneCount, Sp, Minus, Sp, D(1)),
        Seq(BlockSize, Sp, Left, Open, BlockSize, Sp, Minus, Sp, D(1), Right, Close)));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "For a finite symmetric 2-(v,k,1) design with k ≥ 3 and clone count K ≥ 1, the expanded flag graph has vertex connectivity k, edge connectivity min(k+K−1,k(k−1)), and girth three.",
        H("Connectivity and girth of expanded flag graphs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("frasser-flag-girth"), DeclarationHandle.Create(Prefix + "girth_eq_three_of_block"),
                H("Girth from a block triangle"),
                StatementSource.FromAuthor(Statement(
                    Binder(CloneCount, Naturals),
                    Seq(Binder(Block, BlocksType), Sp, Binder(Seq(Point, Sp, OtherPoint, Sp, ThirdPoint), Points)),
                    Girth, Call("I", Point, Block), Call("I", OtherPoint, Block), Call("I", ThirdPoint, Block),
                    NotEqual(Point, OtherPoint), NotEqual(Point, ThirdPoint), NotEqual(OtherPoint, ThirdPoint))),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Three distinct points in a block supply three distinct flags with the same block coordinate. They form a cycle of length three. Every cycle in a simple graph has length at least three. This argument applies for every clone count K, including zero."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("frasser-flag-vertex-connectivity"), DeclarationHandle.Create(Prefix + "vertexConnectivity_eq"),
                H("The point pencil gives a minimum vertex cut"),
                StatementSource.FromAuthor(Statement(
                    Sizes,
                    Seq(Instance("Fintype", Points), Sp, Instance("Finite", BlocksType), Sp, Instance("Nontrivial", Points), Sp,
                        Instance("DecidableEq", Call("Vertex", Incidence, CloneCount))),
                    Kappa, UniqueJoin, BlocksMeet(), PencilSize,
                    ForEach(Block, BlocksType, AtMost(BlockSize, BlockCard)), PositiveK)),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("The relation I records incidence between points of P and blocks of B. A point's pencil is the subtype of blocks incident to it, and each block is represented by the subtype of points incident to that block.")),
                    Paragraph(Text("Deleting the k flags of one point isolates its clone clique. For two distinct points, pair their pencils by matching their common block to itself. The common block gives the direct two-flag route. Each other pair of blocks gives a route through a clone at their intersection. An internal clone determines the block through its point and the starting point. An internal flag determines the matched pair by its block. Thus fewer than k deletions cannot hit every route.")),
                    Paragraph(Text("Within each block, the options consisting of a flag and a designated clone at its point are pairwise disjoint. Each surviving flag can reach a surviving clone using an intact option. Thus the k pencil flags form a minimum vertex cut."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("frasser-flag-edge-connectivity"), DeclarationHandle.Create(Prefix + "edgeConnectivity_eq"),
                H("The minimum of two edge cuts"),
                StatementSource.FromAuthor(Statement(
                    Sizes,
                    Seq(Instance("Finite", Points), Sp, Instance("Finite", BlocksType), Sp, Instance("Nontrivial", Points)),
                    Lambda, UniqueJoin, BlocksMeet(), PencilSize, ExactBlockSize, AtMost(D(2), BlockSize), PositiveK)),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("At threshold n, IsEdgeConnected means that deleting fewer than n edges leaves every pair of vertices reachable. For c = min(k+K−1,k(k−1)), the graph stays connected after any deletion of at most c−1 edges, and a cut of size c disconnects it.")),
                    Paragraph(Text("The cut at one clone has k+K−1 edges. The cut at one point clique together with its flags has one edge for every other point, via the unique joining block. The other points partition into k sets of k−1 according to their joining blocks.")),
                    Paragraph(Text("If a point clique splits into parts of sizes a and K−a, its a(K−a) internal crossings contribute at least K−1. Each of its k flags contributes a further incidence crossing. With point cliques intact, a split block with an opposing flag gives at least k−1 block crossings and all K incidence edges of that flag.")),
                    Paragraph(Text("When every block is whole, a disagreeing incidence contributes K edges. Opposite-side points force distinct disagreements along the matched routes. If all points share a side, any opposite block supplies k disagreements.")),
                    Paragraph(Text("When split blocks agree with their points, give each cross-side point pair m = min(K,k−1) slots. If the joining block is split, its two flags form a crossing edge that determines the point pair and receives its m ≤ k−1 slots. If the joining block is whole, use the incidence edge from the flag on the opposite side from its point clique to the clone indexed by the slot. The edge determines that opposing flag and the clone slot, leaving at most k−1 choices for the partner point in the block. The point sides supply at least v−1 pairs. This gives at least k times min(K,k−1) crossings and suffices for the stated minimum."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("frasser-symmetric-design-connectivity"), DeclarationHandle.Create(Prefix + "symmetricDesign_connectivity"),
                H("The three invariants of a symmetric design"),
                StatementSource.FromAuthor(Statement(
                    Sizes,
                    Seq(Instance("Fintype", Points), Sp, Instance("Finite", BlocksType), Sp, Instance("Nonempty", Points), Sp,
                        Instance("DecidableEq", Call("Vertex", Incidence, CloneCount))),
                    And(Kappa, And(Lambda, Girth)), Equal(Card(Points), Card(BlocksType)), AtMost(D(3), BlockSize),
                    UniqueJoin, ForEach(Block, BlocksType, Equal(Card(BlockPoints), BlockSize)), PositiveK)),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Problem 4 in §6.5 asks for vertex connectivity, edge connectivity, girth, and other structural properties. These formulas give the three named invariants for Definition 3.1, with the graph constructed directly from its finite symmetric design. Here edge connectivity is the greatest natural threshold n for which IsEdgeConnected holds for the graph.")),
                    Paragraph(Text("The blocks through a point partition the other points into sets of size k−1. Hence every pencil has the same size. Counting flags by points and by blocks and using symmetry gives k blocks through each point. For a point outside a block, joining it to the k points of that block gives k distinct blocks through it, exhausting the pencil. Applying this to a point on a second block gives the needed intersection. Three distinct points of any block give the triangle.")),
                    Paragraph(Text("For K equal to one the edge connectivity is k. The two edge-cut sizes first coincide at K equal to (k−1)², and the edge connectivity stays at k(k−1) from that value onward."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("frasser-2026-expanded-flag-graph-connectivity"),
                    ResolutionKind.Proved)))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Operator(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula NotEqual(Formula left, Formula right) => Seq(left, Sp, Neq, Sp, right);

    private static Formula AtMost(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.LessThanOrEqual, right);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);

    private static Formula Card(Formula type) =>
        new Formula.Apply(Seq(Operatorname, Grp(F.Id("Nat")), Dot, Operatorname, Grp(F.Id("card"))), [type]);

    private static Formula Instance(string name, Formula type) =>
        Seq(OpenBracket, Call(name, type), CloseBracket);

    private static Formula Binder(Formula name, Formula type) => Seq(Open, name, Sp, Colon, Sp, type, Close);

    private static Formula ForEach(Formula binder, Formula type, Formula body) =>
        Seq(Forall, Sp, binder, Sp, Colon, Sp, type, Comma, Sp, body);

    private static Formula BlocksMeet()
    {
        Formula b = F.Id("b"), c = F.Id("c"), r = F.Id("r");
        return ForEach(Seq(b, Comma, Sp, c), BlocksType,
            Seq(NotEqual(b, c), Sp, Rightarrow, Sp, Exists, Sp, r, Sp, Colon, Sp, Points, Comma, Sp,
                And(Call("I", r, b), Call("I", r, c))));
    }

    private static Formula Statement(Formula sizes, Formula remainingBinders, Formula conclusion, params Formula[] premises) =>
        Disp(new Formula.Aligned([
            Seq(Amp, Forall, Sp,
                Binder(Points, Seq(Operator("Type"), Sp, F.Id("u"))), Sp,
                Binder(BlocksType, Seq(Operator("Type"), Sp, F.Id("v"))), Sp,
                Binder(Incidence, new Formula.TypeArrow(Points, new Formula.TypeArrow(BlocksType, Operator("Prop")))), Sp,
                sizes),
            Seq(Amp, remainingBinders, Comma),
            .. premises.Select(premise => Seq(Amp, Left, Open, premise, Right, Close, Sp, Rightarrow)),
            Seq(Amp, conclusion)
        ]));
}
