using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpanningTree;

internal sealed class AdjacentDegreeIncidenceCountingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeIncidenceCounting.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Off-path subtree surpluses and disjoint groups along the selected path bound the total incidences.",
        H("Counting selected-leaf incidences"),
        Blocks(
            Node("off-path-subtree-incidence-bounds", "off_path_subtree_incidence_bounds", "Surplus off the selected path",
                "In a rooted subtree off the selected path under the stated incidence restrictions, the number "
                + "of vertices is at least the total number of selected-leaf incidences. The induction also "
                + "supplies a unit surplus when the parent edge is tight, the root has degree two, and the "
                + "parent has multiple incidences.",
                DescribeRole.Theorem),
            Node("path-incidence-score", "path_incidence_score", "Grouping the selected path",
                "The sum along the selected path is bounded by grouping each vertex with multiple incidences "
                + "with its tight predecessor, successor, or an off-path subtree. The grouped contributions are "
                + "disjoint.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
