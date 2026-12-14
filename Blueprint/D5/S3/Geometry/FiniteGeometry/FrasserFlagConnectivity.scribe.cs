using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.FiniteGeometry;

internal sealed class FrasserFlagConnectivityDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/FiniteGeometry/FrasserFlagConnectivity.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/frasser2026flagexpansion");
    private static readonly Formula Graph = Call("graph", F.Id("I"), F.Id("K"));
    private static readonly Formula Kappa = Equal(Call("vertexConnectivity", Graph), F.Id("k"));
    private static readonly Formula Girth = Equal(Call("girth", Graph), D(3));
    private static readonly Formula Lambda = Equal(F.Id("lambda"), Call("min",
        Seq(F.Id("k"), Sp, Plus, Sp, F.Id("K"), Sp, Minus, Sp, D(1)),
        Seq(F.Id("k"), Sp, Left, Open, F.Id("k"), Sp, Minus, Sp, D(1), Right, Close)));

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The expanded flag graph of a finite symmetric 2-(v,k,1) design has vertex connectivity k, edge connectivity min(k+K−1,k(k−1)), and girth three.",
        H("Connectivity and girth of expanded flag graphs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("frasser-flag-girth"), DeclarationHandle.Create(Prefix + "girth_eq_three_of_block"),
                H("Girth from a block triangle"), StatementSource.FromAuthor(Disp(Girth)),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Three distinct points in a block supply three distinct flags with the same block coordinate. They form a cycle of length three. Every cycle in a simple graph has length at least three. This result needs one such block and allows every clone count K."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("frasser-flag-vertex-connectivity"), DeclarationHandle.Create(Prefix + "vertexConnectivity_eq"),
                H("The point pencil gives a minimum vertex cut"), StatementSource.FromAuthor(Disp(Kappa)),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Assume finite point and block types, at least two points, positive K, k blocks through each point, and at least k points per block. Distinct points have a unique joining block. Distinct blocks meet.")),
                    Paragraph(Text("Deleting the k flags of one point isolates its clone clique. For two distinct points, pair their pencils by matching their common block to itself. The common block gives the direct two-flag route. Each other pair of blocks gives a route through a clone at their intersection. An internal clone determines the block through its point and the starting point. An internal flag determines the matched pair by its block. Thus fewer than k deletions cannot hit every route.")),
                    Paragraph(Text("Within each block, the options consisting of a flag and a designated clone at its point are pairwise disjoint. Each surviving flag can reach a surviving clone using an intact option."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("frasser-flag-edge-connectivity"), DeclarationHandle.Create(Prefix + "edgeConnectivity_eq"),
                H("The minimum of two edge cuts"), StatementSource.FromAuthor(Disp(Lambda)),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Use the vertex-connectivity hypotheses with exactly k points per block and k at least two. The theorem states that the displayed value is the greatest natural number n for which deleting fewer than n edges always preserves connectivity.")),
                    Paragraph(Text("The cut at one clone has k+K−1 edges. The cut at one point clique together with its flags has one edge for every other point, via the unique joining block. The other points partition into k sets of k−1 according to their joining blocks.")),
                    Paragraph(Text("If a point clique splits into parts of sizes a and K−a, its a(K−a) internal crossings contribute at least K−1. Each of its k flags contributes a further incidence crossing. With point cliques intact, a split block with an opposing flag gives at least k−1 block crossings and all K incidence edges of that flag.")),
                    Paragraph(Text("When every block is whole, a disagreeing incidence contributes K edges. Opposite-side points force distinct disagreements along the matched routes. If all points share a side, any opposite block supplies k disagreements.")),
                    Paragraph(Text("When split blocks agree with their points, assign min(K,k−1) copies to each cross-side point pair. Its unique block supplies a flag edge if split, or an incidence edge at the opposing flag if whole. Each crossing edge receives at most k−1 copies, since a flagged point in a block has k−1 possible partners. The point sides supply at least v−1 pairs. This gives at least k times min(K,k−1) crossings and suffices for the stated minimum."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("frasser-symmetric-design-connectivity"), DeclarationHandle.Create(Prefix + "symmetricDesign_connectivity"),
                H("The three invariants of a symmetric design"), StatementSource.FromAuthor(Disp(And(Kappa, And(Lambda, Girth)))),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text("Problem 4 in §6.5 asks for vertex connectivity, edge connectivity, girth, and other structural properties. These formulas give the three named invariants for Definition 3.1, with the graph constructed directly from its finite symmetric design. The hypotheses express nonempty points, equally many points and blocks, k points per block, a unique joining block for each distinct pair, k at least three, and K positive.")),
                    Paragraph(Text("The blocks through a point partition the other points into sets of size k−1. Hence every pencil has the same size. Counting flags by points and by blocks and using symmetry gives k blocks through each point. For a point outside a block, joining it to the k points of that block gives k distinct blocks through it, exhausting the pencil. Applying this to a point on a second block gives the needed intersection. Three distinct points of any block give the triangle.")),
                    Paragraph(Text("For K equal to one the edge connectivity is k. The two edge-cut sizes first coincide at K equal to (k−1)², and the edge connectivity stays at k(k−1) from that value onward."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("frasser-2026-expanded-flag-graph-connectivity"),
                    ResolutionKind.Proved,
                    [DeclarationHandle.Create(Prefix + "girth_eq_three_of_block"),
                     DeclarationHandle.Create(Prefix + "vertexConnectivity_eq"),
                     DeclarationHandle.Create(Prefix + "edgeConnectivity_eq")])))));

    private static Formula Call(string name, params Formula[] args) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. args]);

    private static Formula Equal(Formula left, Formula right) =>
        new Formula.Relation(left, FormulaRelationOperator.Equal, right);

    private static Formula And(Formula left, Formula right) =>
        new Formula.Logic(left, FormulaLogicOperator.And, right);
}
