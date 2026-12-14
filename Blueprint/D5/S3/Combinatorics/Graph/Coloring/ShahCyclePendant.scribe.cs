using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class ShahCyclePendantDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant.";
    private static readonly LibraryNoteRef Shah = LibraryNoteRef.Create("D5/L/EdgeLabeling/shah2026hexagonpendant");
    private static readonly LibraryNoteRef LowKapbasov = LibraryNoteRef.Create("D5/L/EdgeLabeling/lowkapbasov2026evencycles");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Lower and balanced forcing bounds for an octagon with five leaves at one vertex.",
        H("The octagon with five pendant edges"),
        Blocks(
            Entry("shah-octagon-target", "target", "The target", DescribeRole.Definition,
                AssessedProvenance.FromLiterature(Shah),
                "The thirteen-vertex graph is Shah's C₈⁵. Vertices 0 through 7 form the cycle in order. " +
                "Vertices 8 through 12 each have an edge to vertex 0."),
            Entry("shah-octagon-copy", "copy_of_cycle", "An ordinary copy", DescribeRole.Theorem,
                AssessedProvenance.FromRepo(Shah),
                "An injective octagon and five distinct additional neighbors of its root embed the target. " +
                "Additional host edges are permitted."),
            Entry("shah-octagon-lower", "not_ordinaryForces_of_le_sixteen", "Avoidance through order sixteen",
                DescribeRole.Theorem, AssessedProvenance.FromLiterature(LowKapbasov),
                "Color the edges within two disjoint sets of eight vertices red and all cross edges blue, as in " +
                "Theorem 3.6 of Low and Kapbasov. A red copy of the connected target needs thirteen vertices in " +
                "one clique. A blue copy needs four cycle vertices and five distinct leaves on the side opposite " +
                "the root, which has only eight vertices. Restricting this coloring gives avoidance at every " +
                "smaller order."),
            Entry("shah-octagon-balanced", "balanced_forces", "Forcing in the balanced colorings",
                DescribeRole.Theorem, AssessedProvenance.FromRepo(Shah),
                "Suppose every vertex has eight red neighbors in the complete host of order seventeen. " +
                "Under avoidance, the red internal degree sum in a blue neighborhood and the blue internal degree sum " +
                "in a red neighborhood are each at most twenty-six. A five-vertex path with distinct attachments " +
                "to the other neighborhood would give the cycle and leave enough neighbors at the root. " +
                "Counting the crossing in the two colors forces the internal degree sums to add to sixty-four."))));

    private static DocumentBlock Entry(string id, string declaration, string title, DescribeRole role,
        AssessedProvenance provenance, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
            StatementSource.WithoutFormula(), provenance, Blocks(Paragraph(Text(prose))), role);
}
