using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.SpanningTree;

internal sealed class AdjacentDegreeIncidenceExchangesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/SpanningTree/AdjacentDegreeIncidenceExchanges.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Tree exchanges limit incidences from selected leaves to vertices in other branches.",
        H("Exchanges across branch cuts"),
        Blocks(
            Node("branch-predecessor-degree-eq-two", "branch_predecessor_degree_eq_two", "The predecessor of an external incidence",
                "Along the path to a selected branch leaf, an incidence from a leaf of a different branch at a "
                + "vertex beyond the root forces that vertex's predecessor to have tree degree two, under the "
                + "extremal-tree and cross-branch hypotheses.",
                DescribeRole.Theorem),
            Node("no-two-leaf-incidences-across-nested-cuts", "no_two_leaf_incidences_across_nested_cuts", "Exchanges across nested cuts",
                "Two incompatible selected-leaf incidences across nested tree cuts are excluded by cutting the "
                + "two tree edges and reconnecting with the ambient incidences. The exchange is assessed with "
                + "the edge degree bound and the extremal leaf count.",
                DescribeRole.Theorem))));

    private static DocumentBlock Node(string id, string name, string title, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))), role);
}
