using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Recovery.Projection;
internal sealed class OrderedGaugeTriangleDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "OrderedGaugeTriangle", H("Ordered true co-contact triangle and duplicate midpoint"), Blocks(
            Describe.Lean(DescribeId.Create("ordered-route-product"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/OrderedGaugeTriangle.ordered_route_product"),
                H("Exact ordered route triangle product"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Literal directed route data for three co-supported labels and their price ordering imply the exact outer coefficient product."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("ordered-route-constraints"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/OrderedGaugeTriangle.ordered_route_constraints"),
                H("Ordered route sign constraints"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The outer coefficient dominates both inner coefficients; two inner coefficients at least one force the outer coefficient above one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("duplicate-cross-middle"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/OrderedGaugeTriangle.duplicate_cross_middle"),
                H("Duplicate cross midpoint and price"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Two unequal duplicate route gauges and equal third-label coefficients force the third price strictly between the copies, and the exact coefficient midpoint identity."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("equal-gauge-floor"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/OrderedGaugeTriangle.equal_gauge_floor"),
                H("Equal co-contact gauges force floor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Literal directed routes with equal positive gauges yield a symmetric coefficient exactly at the floor."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("duplicate-other-pair-floor"),
                DeclarationHandle.Create("D5/S3/Quantum/Recovery/Projection/OrderedGaugeTriangle.duplicate_other_pair_floor"),
                H("Duplicate contact other-pair floor"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Any two other co-supported labels joined to the duplicate pair by equal cross coefficients share their cross coefficient and gauge, and their mutual coefficient is exactly the floor. The geometric support reduction and exhaustive price-order search remain separate written exact certificates."))), DescribeRole.Theorem))));
}
