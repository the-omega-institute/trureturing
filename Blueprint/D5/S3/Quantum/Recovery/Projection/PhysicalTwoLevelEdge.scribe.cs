using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Projection;
internal sealed class PhysicalTwoLevelEdgeDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "PhysicalTwoLevelEdge", H("Physical high-edge two-level contact exclusion"), Blocks(
            Describe.Lean(DescribeId.Create("literal-high-edge-low-triangle-impossible"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/PhysicalTwoLevelEdge.literal_high_edge_low_triangle_impossible"),
                H("Physical high-edge low-intermediate triangle impossible"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual literal endpoint route and owned source cost cap force a loss threshold above sqrt(3)/2. The normalized ordered triangle then contradicts either the small three-ray opposite-cone gains or the one-low four-ray gain bounds. The angular edge reduction is supplied by the written theorem."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-two-low-cross-order-impossible"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/PhysicalTwoLevelEdge.literal_two_low_cross_order_impossible"),
                H("Two-low intermediate cross ordering contradiction"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two actual literal ordered route triangles force compatible cross coefficient order, contrary to the edge-arc cosine comparisons. This is the finite actual-gain core of the remaining two-low case."))), DescribeRole.Theorem))));
}
