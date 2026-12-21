using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances.RadialMoore;

internal sealed class DegreeFourRefutationDocument : IScribeDocumentDefinition
{
    private const string Owner =
        "D5/S3/Combinatorics/Graph/Distances/RadialMoore/DegreeFourRefutation.";
    private static readonly LibraryNoteRef Paper =
        LibraryNoteRef.Create("D5/L/GraphMetrics/lopezmiretpujolastuite2026radialmoore");

    private static Formula Boundary()
    {
        var v = F.Id("V");
        var g = F.Id("G");
        var r = F.Id("r");
        var x = F.Id("x");
        var y = F.Id("y");
        var z = F.Id("z");
        var adj = Seq(g, Dot, F.Id("Adj"));
        return Seq(
            Exists, Sp, Open, v, Sp, Colon, Sp, F.Id("Type"), Close, Sp,
            OpenBracket, Operatorname, Grp(F.Id("Fintype")), Sp, v, CloseBracket, Sp,
            Open, g, Sp, Colon, Sp, Operatorname, Grp(F.Id("SimpleGraph")), Sp, v, Close, Sp,
            OpenBracket, Operatorname, Grp(F.Id("DecidableRel")), Sp, adj, CloseBracket, Sp,
            Open, r, Sp, Colon, Sp, v, Close, Comma, Nl,
            Lvert, Sp, v, Sp, Rvert, Sp, Eq, Sp, D(1, 7), Sp, Land, Sp,
            Seq(g, Dot, F.Id("IsRegularOfDegree"), Sp, D(4)), Sp, Land, Sp,
            Seq(g, Dot, F.Id("Connected")), Sp, Land, Nl,
            Open, Forall, Sp, y, Comma, Sp, Dist(g, r, y), Sp, Leq, Sp, D(2), Close, Sp,
            Land, Nl,
            Open, Forall, Sp, x, Sp, y, Sp, z, Comma, Sp, D(2), Sp, Lt, Sp,
            Dist(g, x, y), Sp, Rightarrow, Sp, D(2), Sp, Lt, Sp, Dist(g, x, z),
            Sp, Rightarrow, Sp, y, Sp, Eq, Sp, z, Close);
    }

    private static Formula Dist(Formula graph, Formula a, Formula b) =>
        Seq(graph, Dot, F.Id("dist"), Open, a, Comma, Sp, b, Close);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A central vertex and at most one distant vertex per row are incompatible at Moore order seventeen and degree four.",
        H("The degree-four radius-two boundary for radial Moore graphs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("degree-four-radius-two-claim"),
                DeclarationHandle.Create(Owner + "claim"),
                H("The degree-four boundary class"),
                StatementSource.FromAuthor(Disp(Boundary())),
                AssessedProvenance.FromRepo(Paper),
                Blocks(Paragraph(Text(
                    "The root is within distance two of every vertex. For each vertex, two vertices beyond distance two from it must coincide. The type of vertices is finite and graph adjacency is decidable."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("degree-four-radius-two-result"),
                DeclarationHandle.Create(Owner + "result"),
                H("Nonexistence at degree four"),
                StatementSource.FromAuthor(Disp(new Formula.Not(F.Id("claim")))),
                AssessedProvenance.FromRepo(Paper),
                Blocks(
                    Paragraph(Text(
                        "At a root within distance two of every vertex, the four neighbors head four disjoint triples. The off-diagonal short-walk counts in each row sum to sixteen. A row with an outlier has precisely one doubled entry. The exceptional branch margins form disjoint directed cycles, giving five cases up to relabeling.")),
                    Paragraph(Text(
                        "The six cross-triple Boolean blocks are enumerated by their row and column margins. The split certificates exhaust the block choices. Every terminal branch either has an empty block choice or forces short-walk multiplicities outside the permitted row bounds.")),
                    Paragraph(Text(
                        "Definition 2.1 of López, Miret, Pujolàs and Tuite gives the unique-outlier condition at each noncentral vertex. Central vertices have no outlier and supply the root. At degree four and radius two the Moore order is seventeen, so the class in Definition 2.1 is empty in these parameters. Any counterexample to Problem 4.1 must have other parameters."))),
                DescribeRole.Theorem)),
        []));
}
