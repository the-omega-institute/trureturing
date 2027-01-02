using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.HigherUnbiased;

internal sealed class ModalPairAggregateDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Measurement/HigherUnbiased/ModalPairAggregate.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "ModalPairAggregate", H("Modal Pair Aggregate"), Blocks(
            Paragraph(Text("Actual protected contrast-product Parseval and disjoint-square norm; strict weighted summation and scalar-zero midpoint aggregate saturation, including a literal grouped coefficient interface.")),
            Describe.Lean(DescribeId.Create("tensor-pair-parseval"), DeclarationHandle.Create(Prefix + "tensor_pair_parseval"),
                H("tensor pair parseval"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Actual mixed product coefficients satisfy Parseval using the protected contrast reconstruction."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pair-tensor-norm"), DeclarationHandle.Create(Prefix + "pair_tensor_norm"),
                H("pair tensor norm"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Disjoint repeated supports give the exact full coefficient norm 1/n."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("grouped-pair-tensor-norm"), DeclarationHandle.Create(Prefix + "grouped_pair_tensor_norm"),
                H("grouped pair tensor norm"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("grouped pair tensor norm."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("mixed-tensor-outside-groups"), DeclarationHandle.Create(Prefix + "mixed_tensor_outside_groups"),
                H("mixed tensor outside groups"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The isolated product algebra makes mixed coefficients vanish within either group."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("strict-weighted-sum-no-go"), DeclarationHandle.Create(Prefix + "strict_weighted_sum_no_go"),
                H("strict weighted sum no go"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Three equal positive full product norms contradict a pointwise strict weighted pair inequality."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("product-dot-sq-bound"), DeclarationHandle.Create(Prefix + "product_dot_sq_bound"),
                H("product dot sq bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Literal Lagrange identity and three-pair scalar Cauchy bound squared."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("product-dot-sq-equal"), DeclarationHandle.Create(Prefix + "product_dot_sq_equal"),
                H("product dot sq equal"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Saturation of the scalar Cauchy bound forces equal coefficient moduli."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("product-dot-abs-bound"), DeclarationHandle.Create(Prefix + "product_dot_abs_bound"),
                H("product dot abs bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("product dot abs bound."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-pair-aggregate-saturation"), DeclarationHandle.Create(Prefix + "zero_pair_aggregate_saturation"),
                H("zero pair aggregate saturation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fixed scalar-zero pair midpoint equations force saturation of every coefficient triple."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-strict-group-pair-no-go"), DeclarationHandle.Create(Prefix + "literal_strict_group_pair_no_go"),
                H("literal strict group pair no go"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact aggregate obstruction for a fixed pair of actual isolated modal groups."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("literal-zero-pair-equal-modulus"), DeclarationHandle.Create(Prefix + "literal_zero_pair_equal_modulus"),
                H("literal zero pair equal modulus"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Scalar-zero literal pair forces a nonzero equal-modulus tensor at some third group."))), DescribeRole.Theorem)
        )));
}
