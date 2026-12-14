using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant;

internal sealed class UnbalancedDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Unbalanced.";
    private static readonly LibraryNoteRef Shah = LibraryNoteRef.Create("D5/L/EdgeLabeling/shah2026hexagonpendant");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A high-degree coloring reduces to a bipartite crossing and nine marked matrix cases.",
        H("Crossing and marked matrix reductions"),
        Blocks(
            Entry("shah-copy-or-marked-cycle", "copy_or_marked_cycle", "The high-degree reduction",
                "Choose nine or ten red neighbors of the center, taking ten whenever available. Apply the " +
                "bipartite alternative between eight of these neighbors and six vertices outside the chosen " +
                "set and the center. A red path closes at the center and leaves five red neighbors unused. " +
                "A blue cycle gives a partition into two sets of eight after the center is removed."),
            Entry("shah-off-cycle-card", "off_cycle_card", "The off-cycle side",
                "Removing the center and eight cycle vertices from the seventeen-vertex host leaves eight vertices."),
            Entry("shah-marked-row", "red_neighbor_in_row", "Positive crossing constraints",
                "Five blue cross edges from a marked row would give five leaves. An unmarked row can use the " +
                "center as a blue leaf and needs only four blue cross edges."),
            Entry("shah-marked-path", "blue_edge_on_path", "Negative crossing constraints",
                "A seven-vertex red path with marked ends and five unused marks closes at the center and " +
                "uses those marks for its pendant vertices."),
            Entry("shah-forces-from-cases", "ordinaryForces_seventeen_of_cases", "Forcing from the two cases",
                "The balanced result covers degree eight throughout. Otherwise one color has a vertex of " +
                "degree at least nine. The bipartite alternative and forcing in every marked cycle give the upper bound."),
            Entry("shah-lex-relabel", "lex_relabel", "Simultaneous lexicographic order",
                "A lexicographically maximal rectangular Boolean matrix among the permutations of rows and columns " +
                "within their respective marked and unmarked blocks has both axes in decreasing lexicographic order."),
            Entry("shah-marked-matrix", "exists_avoidingMatrix", "The avoiding matrix",
                "Put the marks first within each side. A lexicographically maximal matrix over the remaining " +
                "row and column permutations satisfies both order constraints. The row and path constraints " +
                "follow from the two color avoidance hypotheses."),
            Entry("shah-ramsey-certificate-reduction", "ramsey_seventeen_of_certificates", "Exact order from finite obligations",
                "The bipartite alternative and exclusion of the nine marked matrices give forcing at order " +
                "seventeen. The two-clique coloring gives avoidance at every smaller order. The companion " +
                "bipartite and exact results discharge the finite hypotheses by kernel-checked replay."))));

    private static DocumentBlock Entry(string id, string declaration, string title, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Shah),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
