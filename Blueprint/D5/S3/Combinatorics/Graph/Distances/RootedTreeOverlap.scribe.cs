using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class RootedTreeOverlapDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/RootedTreeOverlap.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A graph is a tree exactly when it has a level function for some root, and the distance of two "
        + "vertices of a tree is determined by their levels and by the number of edges that their root paths "
        + "share.",
        H("Root paths and distances in a tree"),
        Blocks(
            Paragraph(
                Text("All graphs are simple and may be infinite. The distance "),
                M(Op("dist"), Underscore, Grp(F.Id("G")), Open, F.Id("v"), Comma, Sp, F.Id("w"), Close),
                Text(" is the length of a shortest walk between two vertices, and it is zero by convention "
                    + "when there is no walk. A tree is a connected graph without cycles; in a tree any two "
                    + "vertices are joined by exactly one path.")),
            Definition("commonEdges", "The common part of two root paths", CommonEdgesFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Here "),
                    M(Lvert, Sp, F.Id("P"), Sp, Rvert),
                    Text(" is the number of edges of the path "),
                    M(F.Id("P")),
                    Text(", and "),
                    M(F.Id("P"), Open, F.Id("m"), Close),
                    Text(" is the vertex that "),
                    M(F.Id("P")),
                    Text(" reaches after "),
                    M(F.Id("m")),
                    Text(" edges. In a tree the two paths are unique, and the number counts the edges before "
                        + "they separate. It is also known as the Gromov product of "),
                    M(F.Id("v")),
                    Text(" and "),
                    M(F.Id("a")),
                    Text(" with base point "),
                    M(F.Id("o")),
                    Text(". The Gromov product of a metric space is defined by a formula in the distances; "
                        + "for a tree the distance theorem on this page is that formula."))),
            Definition("IsLevel", "Level functions", IsLevelFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("Only the root has level zero, neighbours differ by one level, and every other "
                        + "vertex has exactly one neighbour one level below it."))),
            Theorem("isLevel_iff", "Level functions characterize trees", IsLevelIffFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("To prove that a graph is a tree it is therefore enough to guess the distance from "
                        + "one vertex and to check the four local conditions.")),
                Paragraph(
                    Text("If "),
                    M(F.Id("l")),
                    Text(" is a level function, then stepping down repeatedly leads from every vertex to "),
                    M(F.Id("o")),
                    Text(", so the graph is connected and "),
                    M(F.Id("l")),
                    Text(" is the distance from "),
                    M(F.Id("o")),
                    Text(". A cycle would have a vertex of highest level with two different neighbours below "
                        + "it. Conversely, in a tree the neighbour below a vertex is the next vertex on the "
                        + "path to the root."))),
            Theorem("dist_add_two_mul_commonEdges", "Distance from levels and overlap", DistAddTwoMulCommonEdgesFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The path from "),
                    M(F.Id("v")),
                    Text(" to "),
                    M(F.Id("a")),
                    Text(" goes down to the point where the two root paths separate and up again. The common "
                        + "part is counted in both levels but not in the distance."))),
            Theorem("commonEdges_congr", "The overlap depends on finitely many edges", CommonEdgesCongrFormula(), AssessedProvenance.FromRepo(),
                Paragraph(
                    Text("The overlap with the path to "),
                    M(F.Id("a")),
                    Text(" is at most the level of "),
                    M(F.Id("a")),
                    Text(". So it depends only on that many edges of the path to "),
                    M(F.Id("v")),
                    Text(". If "),
                    M(F.Id("P")),
                    Text(" is shorter than "),
                    M(F.Id("m")),
                    Text(", then "),
                    M(F.Id("P"), Open, F.Id("m"), Close),
                    Text(" is its last vertex."))))));

    private static DocumentBlock Theorem(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Theorem);

    private static DocumentBlock Definition(
        string name, string title, Formula formula, AssessedProvenance provenance, params DocumentBlock[] text) =>
        Describe.Lean(DescribeId.Create(Slug(name)), DeclarationHandle.Create(Owner + name), H(title),
            StatementSource.FromAuthor(formula), provenance, Blocks(text), DescribeRole.Definition);

    private static Inline M(params Formula[] items) => Math(In(Seq(items)));

    private static Formula Rows(params Formula[] rows) => Disp(new Formula.Aligned([.. rows]));

    private static Formula Row(params Formula[] items) => Seq(Amp, Seq(items));

    private static Formula Op(string name) => Seq(Operatorname, Grp(F.Id(name)));

    private static string Slug(string name) =>
        "rooted-tree-overlap-" + name.Replace('_', '-').Replace('.', '-').ToLowerInvariant();

    private static Formula CommonEdgesFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("V"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("G"), Sp, Colon, Sp,
            Op("Graph"), Open, F.Id("V"), Close, Close, Open, F.Id("o"), Comma, Sp, F.Id("v"), Comma, Sp, F.Id("a"),
            Sp, Colon, Sp, F.Id("V"), Close, Comma, SemiSpace, Op("common"), Underscore, Grp(F.Id("G"), Comma,
            F.Id("o")), Open, F.Id("v"), Comma, Sp, F.Id("a"), Close, Eq),
        Row(
            Quad, Sp, Op("sup"), OpenBrace, F.Id("n"), Sp, InMacro, Sp, Mathbb, Grp(F.Id("N")), Sp, Mid, Sp, Exists,
            Sp, Open, F.Id("P"), Sp, Colon, Sp, Op("Path"), Underscore, Grp(F.Id("G")), Open, F.Id("o"), Comma, Sp,
            F.Id("v"), Close, Close, Open, F.Id("R"), Sp, Colon, Sp, Op("Path"), Underscore, Grp(F.Id("G")), Open,
            F.Id("o"), Comma, Sp, F.Id("a"), Close, Close, Comma),
        Row(
            Quad, Sp, Quad, Sp, F.Id("n"), Sp, Leq, Sp, Lvert, Sp, F.Id("P"), Sp, Rvert, Sp, Land, Sp, F.Id("n"), Sp,
            Leq, Sp, Lvert, Sp, F.Id("R"), Sp, Rvert, Sp, Land, Sp, Forall, Sp, Open, F.Id("m"), Sp, Colon, Sp,
            Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace, F.Id("m"), Sp, Leq, Sp, F.Id("n"), Sp, Rightarrow, Sp,
            F.Id("P"), Open, F.Id("m"), Close, Eq, F.Id("R"), Open, F.Id("m"), Close, CloseBrace));

    private static Formula IsLevelFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("V"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("G"), Sp, Colon, Sp,
            Op("Graph"), Open, F.Id("V"), Close, Close, Open, F.Id("o"), Sp, Colon, Sp, F.Id("V"), Close, Open,
            F.Id("l"), Sp, Colon, Sp, F.Id("V"), Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close, Comma, SemiSpace,
            Op("Level"), Open, F.Id("G"), Comma, Sp, F.Id("o"), Comma, Sp, F.Id("l"), Close, Sp, Leftrightarrow),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("v"), Sp, Colon, Sp, F.Id("V"), Close, Comma, SemiSpace, F.Id("l"),
            Open, F.Id("v"), Close, Eq, D(0), Sp, Leftrightarrow, Sp, F.Id("v"), Eq, F.Id("o"), Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("v"), Comma, Sp, F.Id("w"), Sp, Colon, Sp, F.Id("V"),
            Close, Comma, SemiSpace, Op("Adj"), Underscore, Grp(F.Id("G")), Open, F.Id("v"), Comma, Sp, F.Id("w"),
            Close, Sp, Rightarrow, Sp, F.Id("l"), Open, F.Id("w"), Close, Eq, F.Id("l"), Open, F.Id("v"), Close, Plus,
            D(1), Sp, Lor, Sp, F.Id("l"), Open, F.Id("v"), Close, Eq, F.Id("l"), Open, F.Id("w"), Close, Plus, D(1),
            Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("v"), Sp, Colon, Sp, F.Id("V"), Close, Comma, SemiSpace,
            F.Id("l"), Open, F.Id("v"), Close, Sp, Neq, Sp, D(0), Sp, Rightarrow, Sp, Exists, Sp, Open, F.Id("w"), Sp,
            Colon, Sp, F.Id("V"), Close, Comma, SemiSpace, Op("Adj"), Underscore, Grp(F.Id("G")), Open, F.Id("v"),
            Comma, Sp, F.Id("w"), Close, Sp, Land, Sp, F.Id("l"), Open, F.Id("v"), Close, Eq, F.Id("l"), Open,
            F.Id("w"), Close, Plus, D(1), Close),
        Row(
            Quad, Sp, Land, Sp, Open, Forall, Sp, Open, F.Id("v"), Comma, Sp, F.Id("w"), Comma, Sp, F.Id("u"), Sp,
            Colon, Sp, F.Id("V"), Close, Comma, SemiSpace, Op("Adj"), Underscore, Grp(F.Id("G")), Open, F.Id("v"),
            Comma, Sp, F.Id("w"), Close, Sp, Rightarrow, Sp, Op("Adj"), Underscore, Grp(F.Id("G")), Open, F.Id("v"),
            Comma, Sp, F.Id("u"), Close, Sp, Rightarrow, Sp, F.Id("l"), Open, F.Id("v"), Close, Eq, F.Id("l"), Open,
            F.Id("w"), Close, Plus, D(1), Sp, Rightarrow, Sp, F.Id("l"), Open, F.Id("v"), Close, Eq, F.Id("l"), Open,
            F.Id("u"), Close, Plus, D(1), Sp, Rightarrow, Sp, F.Id("w"), Eq, F.Id("u"), Close));

    private static Formula IsLevelIffFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("V"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("G"), Sp, Colon, Sp,
            Op("Graph"), Open, F.Id("V"), Close, Close, Open, F.Id("o"), Sp, Colon, Sp, F.Id("V"), Close, Open,
            F.Id("l"), Sp, Colon, Sp, F.Id("V"), Sp, To, Sp, Mathbb, Grp(F.Id("N")), Close, Comma),
        Row(
            Quad, Sp, Op("Level"), Open, F.Id("G"), Comma, Sp, F.Id("o"), Comma, Sp, F.Id("l"), Close, Sp,
            Leftrightarrow, Sp, Op("Tree"), Open, F.Id("G"), Close, Sp, Land, Sp, Forall, Sp, Open, F.Id("v"), Sp,
            Colon, Sp, F.Id("V"), Close, Comma, SemiSpace, F.Id("l"), Open, F.Id("v"), Close, Eq, Op("dist"),
            Underscore, Grp(F.Id("G")), Open, F.Id("o"), Comma, Sp, F.Id("v"), Close));

    private static Formula DistAddTwoMulCommonEdgesFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("V"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("G"), Sp, Colon, Sp,
            Op("Graph"), Open, F.Id("V"), Close, Close, Comma, SemiSpace, Op("Tree"), Open, F.Id("G"), Close, Sp,
            Rightarrow, Sp, Forall, Sp, Open, F.Id("o"), Comma, Sp, F.Id("v"), Comma, Sp, F.Id("a"), Sp, Colon, Sp,
            F.Id("V"), Close, Comma),
        Row(
            Quad, Sp, Op("dist"), Underscore, Grp(F.Id("G")), Open, F.Id("v"), Comma, Sp, F.Id("a"), Close, Plus,
            D(2), Op("common"), Underscore, Grp(F.Id("G"), Comma, F.Id("o")), Open, F.Id("v"), Comma, Sp, F.Id("a"),
            Close, Eq, Op("dist"), Underscore, Grp(F.Id("G")), Open, F.Id("o"), Comma, Sp, F.Id("v"), Close, Plus,
            Op("dist"), Underscore, Grp(F.Id("G")), Open, F.Id("o"), Comma, Sp, F.Id("a"), Close));

    private static Formula CommonEdgesCongrFormula() => Rows(
        Row(
            Forall, Sp, Open, F.Id("V"), Sp, Colon, Sp, Op("Type"), Close, Open, F.Id("G"), Sp, Colon, Sp,
            Op("Graph"), Open, F.Id("V"), Close, Close, Comma, SemiSpace, Op("Tree"), Open, F.Id("G"), Close, Sp,
            Rightarrow, Sp, Forall, Sp, Open, F.Id("o"), Comma, Sp, F.Id("v"), Comma, Sp, F.Id("w"), Comma, Sp,
            F.Id("a"), Sp, Colon, Sp, F.Id("V"), Close, Open, F.Id("P"), Sp, Colon, Sp, Op("Path"), Underscore,
            Grp(F.Id("G")), Open, F.Id("o"), Comma, Sp, F.Id("v"), Close, Close, Open, F.Id("R"), Sp, Colon, Sp,
            Op("Path"), Underscore, Grp(F.Id("G")), Open, F.Id("o"), Comma, Sp, F.Id("w"), Close, Close, Comma),
        Row(
            Quad, Sp, Open, Forall, Sp, Open, F.Id("m"), Sp, Colon, Sp, Mathbb, Grp(F.Id("N")), Close, Comma,
            SemiSpace, F.Id("m"), Sp, Leq, Sp, Op("dist"), Underscore, Grp(F.Id("G")), Open, F.Id("o"), Comma, Sp,
            F.Id("a"), Close, Sp, Rightarrow, Sp, F.Id("P"), Open, F.Id("m"), Close, Eq, F.Id("R"), Open, F.Id("m"),
            Close, Close, Sp, Rightarrow, Sp, Op("common"), Underscore, Grp(F.Id("G"), Comma, F.Id("o")), Open,
            F.Id("v"), Comma, Sp, F.Id("a"), Close, Eq, Op("common"), Underscore, Grp(F.Id("G"), Comma, F.Id("o")),
            Open, F.Id("w"), Comma, Sp, F.Id("a"), Close));
}
