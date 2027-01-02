using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.HigherUnbiased;

internal sealed class ZeroPairLiteralAggregateDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Measurement/HigherUnbiased/ZeroPairLiteralAggregate.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "ZeroPairLiteralAggregate", H("Zero Pair Literal Aggregate"), Blocks(
            Paragraph(Text("Literal signed scalar-zero midpoint equations imply actual grouped contrast coefficient aggregate equality and select a nonzero equal-modulus triple in a third group.")),
            Describe.Lean(DescribeId.Create("axis-projection"), DeclarationHandle.Create(Prefix + "axisProjection"),
                H("axisProjection"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Projection of the fixed pair midpoint axis under a literal third rotation."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("axis-projection-norm"), DeclarationHandle.Create(Prefix + "axisProjection_norm"),
                H("axisProjection norm"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("axisProjection norm."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-midpoint-literal"), DeclarationHandle.Create(Prefix + "zero_midpoint_literal"),
                H("zero midpoint literal"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Signed scalar-zero midpoint equations are obtained without dividing by tensor weights."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("grouped-mixed-tensor-zero"), DeclarationHandle.Create(Prefix + "grouped_mixed_tensor_zero"),
                H("grouped mixed tensor zero"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("All mixed tensor coefficients landing in either original group vanish by product closure."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-pair-literal-equal-modulus"), DeclarationHandle.Create(Prefix + "zero_pair_literal_equal_modulus"),
                H("zero pair literal equal modulus"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Actual scalar-zero pair forces an equal-modulus nonzero tensor in a third group, from literal frame equations."))), DescribeRole.Theorem)
        )));
}
