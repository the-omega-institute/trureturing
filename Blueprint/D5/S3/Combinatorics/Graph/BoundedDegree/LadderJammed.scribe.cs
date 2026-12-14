using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.BoundedDegree;

internal sealed class LadderJammedDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/BoundedDegree/LadderJammed.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/AdjacencyProduct/higuitadiazlopezroldancorrea2026ladderquestions");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Local column transitions count maximal independent sets of a two-row strip at every occupancy.",
        H("Jammed configurations of open ladders"),
        Blocks(
            Paragraph(Text("Higuita-Diaz, López and Roldán-Correa identify two-row ladders as an open family for the sequential-versus-static occupancy comparison. "
                + "A jammed configuration is a maximal independent vertex set. "
                + "[arXiv:2611.14718v3, §5.5](https://arxiv.org/html/2611.14718v3#S5.SS5.p2)")),
            Node("columns", "columns", "Full columns and singleton ends",
                "Take m copies of the two-row column. Prepend the left singleton column when supplied and append the right singleton column when supplied.", DescribeRole.Definition),
            Node("strip-graph", "graph", "Graph of a column profile",
                "Use the induced subgraph of the box product of the column path with the complete graph on two rows. A vertex survives exactly when its row is available in its column.", DescribeRole.Definition),
            Node("ladder-graph", "graphWithEnds", "Open ladder with ends",
                "The column profile has m full columns between the optional singleton ends. At m = 0 it gives the empty graph, one vertex, or two vertices joined exactly when both ends have the same row.", DescribeRole.Definition),
            Node("step", "Step", "Local column transition",
                "An occupied column uses an available row and neither adjacent choice uses that row. For an empty column, each available row must be occupied in at least one adjacent column.", DescribeRole.Definition),
            Node("valid-from", "ValidFrom", "Boundary conditions for the transfer",
                "Each column obeys the local transition. The left neighbor of the first column is prescribed and the right neighbor of the final column is empty.", DescribeRole.Definition),
            Node("jammed-equivalence", "jammedEquiv", "Transfer words and jammed configurations",
                "With both exterior choices empty, the finite words of valid column choices are in bijection with the jammed sets. The map selects the indicated vertex of every occupied column. Its inverse reads occupancy by column. Rungs prevent two simultaneous choices in a column, and horizontal edges supply domination of empty columns.", DescribeRole.Definition),
            Node("rank", "rank", "Rank of a column word",
                "Rank counts the columns with a selected row.", DescribeRole.Definition),
            Node("cardinality", "jammedEquiv_card", "The bijection preserves occupancy",
                "For every column profile and every valid word, the associated jammed set has cardinality equal to the rank of the word. Projection to columns is a bijection onto its occupied columns.", DescribeRole.Theorem),
            Node("transfer", "transfer", "Transfer recurrence by rank",
                "Fix the left neighbor and the first choice. For each possible next choice, check the transition at the first column and recurse on the suffix with the remaining rank. An empty suffix contributes one exactly when its first choice is empty and the remaining rank is zero.", DescribeRole.Definition),
            Node("jammed-rank-count", "jammedRankCount", "Jammed configurations at a fixed rank",
                "Count the jammed sets with exactly the prescribed number of vertices.", DescribeRole.Definition),
            Node("rank-count", "jammedRankCount_eq_transfer", "Exact rank count",
                "For every finite column profile and every natural rank, the number of jammed sets at that rank is the sum of the three transfer counts with empty left exterior, over the empty choice and either occupied row. The recurrence checks original row labels at both ends.", DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string declaration, string title, string prose,
        DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Owner + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
