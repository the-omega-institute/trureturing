using static StrataLint.Scribe.DefinitionDsl;
using static StrataLint.Scribe.FormulaDsl;
using F = StrataLint.Scribe.FormulaDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.PendantTheta;

internal sealed class ConnectedSelectionsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Graph/PendantTheta/ConnectedSelections";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/shao2026roots");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Both terminals and one complete internal pair characterize connected dominating selections in the pendant theta graph.",
        H("Connected dominating selections in pendant theta graphs"),
        Blocks(
            Definition("vertex", "Vertex", "The vertex type", AssessedProvenance.FromRepo(),
                "For every natural number n, Vertex n is the disjoint sum of Fin 4 and Fin n × Bool. The left summand labels the two terminals and their pendant leaves. The right summand labels the internal vertices by a path index and a side."),
            Definition("terminal-s", "terminalS", "The first terminal", AssessedProvenance.FromRepo(),
                "In Vertex n for any natural n, the first terminal s is the left injection of 0 in Fin 4."),
            Definition("terminal-t", "terminalT", "The second terminal", AssessedProvenance.FromRepo(),
                "In Vertex n for any natural n, the second terminal t is the left injection of 1 in Fin 4."),
            Definition("leaf-s", "leafS", "The leaf at the first terminal", AssessedProvenance.FromRepo(),
                "In Vertex n for any natural n, the pendant leaf at s is the left injection of 2 in Fin 4."),
            Definition("leaf-t", "leafT", "The leaf at the second terminal", AssessedProvenance.FromRepo(),
                "In Vertex n for any natural n, the pendant leaf at t is the left injection of 3 in Fin 4."),
            Definition("path-vertex", "pathVertex", "The internal vertices of a path", AssessedProvenance.FromRepo(),
                "For any natural n, index i in Fin n and Boolean b, pathVertex i b is the right injection of (i, b) in Vertex n. The false side faces s and the true side faces t."),
            Definition("theta-graph", "thetaGraph", "The pendant theta graph", AssessedProvenance.FromRepo(),
                "For any natural n, thetaGraph n is the simple graph on Vertex n. The edges are s to its leaf, t to its leaf, and, for each i in Fin n, the three successive edges from s through pathVertex i false and pathVertex i true to t. Adjacency allows either orientation of each of these edges."),
            Definition("is-dominating-set", "IsDominatingSet", "Domination by a vertex selection",
                AssessedProvenance.FromLiterature(Source),
                "For any natural n and finite subset S of Vertex n, IsDominatingSet S means that every vertex of thetaGraph n either belongs to S or has a neighbor in S."),
            Definition("is-connected-dominating-set", "IsConnectedDominatingSet", "Connected domination",
                AssessedProvenance.FromLiterature(Source),
                "For any natural n and finite subset S of Vertex n, IsConnectedDominatingSet S requires that S dominates thetaGraph n and that the subgraph induced on S is nonempty and has a path between every pair of its vertices."),
            Describe.Lean(
                DescribeId.Create("connected-dominating-iff"),
                DeclarationHandle.Create(Module + ".connected_dominating_iff"),
                H("Both terminals and a complete internal pair"),
                StatementSource.FromAuthor(Characterization()),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Write s and t for the terminals and p for pathVertex. For either pendant leaf, domination selects the leaf or its unique neighbor. If the leaf itself is selected, domination at the opposite leaf guarantees a distinct selected vertex. A path to that vertex must start through the first leaf’s terminal. Thus both terminals belong to S.")),
                    Paragraph(Text(
                        "Group each terminal with its pendant leaf and the internal vertices facing it. Edges between the two groups are precisely the edges between the two internal vertices of a single path. Reachability between the selected terminals forces such an edge in the induced graph.")),
                    Paragraph(Text(
                        "Conversely, the two terminals dominate every vertex. Each other selected vertex is adjacent to its terminal, and the complete internal pair connects the terminals. The equivalence includes n = 0, when the existential condition has no witness."))),
                DescribeRole.Theorem))));

    private static DocumentBlock Definition(string id, string name, string title,
        AssessedProvenance provenance, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Module + "." + name),
            H(title), StatementSource.WithoutFormula(), provenance,
            Blocks(Paragraph(Text(prose))), DescribeRole.Definition);

    private static Formula Characterization()
    {
        Formula n = F.Id("n"), selection = F.Id("S"), i = F.Id("i");
        var naturals = Seq(Mathbb, Grp(F.Id("N")));
        var selections = Call("Finset", Call("Vertex", n));
        var left = Call("p", i, F.Id("false"));
        var right = Call("p", i, F.Id("true"));
        return Disp(Seq(Forall, Sp, Open, n, Colon, Sp, naturals, Close, Sp,
            Open, selection, Colon, Sp, selections, Close, Comma, Sp,
            Call("IsConnectedDominatingSet", selection), Sp, Iff, Sp,
            F.Id("s"), Sp, InMacro, Sp, selection, Sp, Land, Sp,
            F.Id("t"), Sp, InMacro, Sp, selection, Sp, Land, Sp,
            Open, Exists, Sp, Open, i, Colon, Sp, Call("Fin", n), Close, Comma, Sp,
            left, Sp, InMacro, Sp, selection, Sp, Land, Sp,
            right, Sp, InMacro, Sp, selection, Close));
    }

    private static Formula Call(string name, params Formula[] arguments) =>
        new Formula.FunctionCall(FormulaIdentifier.Create(name), [.. arguments]);
}
