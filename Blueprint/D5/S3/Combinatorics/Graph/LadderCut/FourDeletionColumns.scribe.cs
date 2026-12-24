using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.LadderCut;

internal sealed class FourDeletionColumnsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/LadderCut/FourDeletionColumns.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Projection to occupied columns detects connectivity in a circular or Möbius ladder. For n ≥ 5 this gives the facets of the four-deletion cut complex.",
        H("Four-deletion faces in column coordinates"),
        Blocks(
            Node("components", "rowComponentEquivColumn", "Components of the occupied-column graph", DescribeRole.Definition,
                "Project each surviving vertex to its column. The surviving rung joins both vertices when both remain, and every projected rail edge has a surviving lift. This gives an equivalence of connected components."),
            Node("connected", "row_connected_iff_column_connected", "Connectivity after projection", DescribeRole.Theorem,
                "Projection preserves and reflects connectivity, including the requirement that the graph has a vertex."),
            Node("pattern", "fourDeletionPattern", "The three disconnecting patterns", DescribeRole.Definition,
                "Two empty columns disconnect the ladder exactly when they are nonadjacent. With one empty column, a blocked boundary with two occupied ends disconnects the surviving path. With no empty column, two distinct blocked boundaries disconnect the cycle. At an occupied blocked boundary, the two unique survivors are unmatched by the rail edges."),
            Node("classification", "row_not_connected_iff_fourDeletionPattern", "Disconnection after four deletions", DescribeRole.Theorem,
                "Each empty column spends two deletions, and a column with a single deletion spends one. For a four-element deletion set the three patterns exhaust the possibilities for disconnection."),
            Node("complex", "fourDeletionCutComplex", "The cut complex", DescribeRole.Definition,
                "The faces are nonempty subsets of four-element deletion sets whose complements induce disconnected graphs."),
            Node("facets", "fourDeletionCutComplex_facet_iff", "Facets of the cut complex", DescribeRole.Theorem,
                "A facet is exactly a four-element deletion set with one of the three disconnecting column patterns."))));

    private static DocumentBlock Node(string id, string declaration, string title, DescribeRole role, string text) =>
        Describe.Lean(DescribeId.Create("four-deletion-columns-" + id), DeclarationHandle.Create(Owner + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(text))), role);
}
