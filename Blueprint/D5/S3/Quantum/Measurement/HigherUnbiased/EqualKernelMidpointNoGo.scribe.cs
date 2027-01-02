using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.HigherUnbiased;

internal sealed class EqualKernelMidpointNoGoDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Measurement/HigherUnbiased/EqualKernelMidpointNoGo.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "EqualKernelMidpointNoGo", H("Equal Kernel Midpoint No Go"), Blocks(
            Paragraph(Text("Actual nonzero-coordinate equal-kernel midpoint no-go from weighted Davenport equality and the exact positive quaternion matching-sum contradiction.")),
            Describe.Lean(DescribeId.Create("pair-squares"), DeclarationHandle.Create(Prefix + "pairSquares"),
                H("pairSquares"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Squared coordinates of the relative rotation quaternion, from its midpoint axis."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("pair-squares-sum"), DeclarationHandle.Create(Prefix + "pairSquares_sum"),
                H("pairSquares sum"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("pairSquares sum."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pair-squares-match"), DeclarationHandle.Create(Prefix + "pairSquares_match"),
                H("pairSquares match"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("pairSquares match."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("pair-squares-symm"), DeclarationHandle.Create(Prefix + "pairSquares_symm"),
                H("pairSquares symm"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("pairSquares symm."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("equal-kernel-midpoint-no-go"), DeclarationHandle.Create(Prefix + "equal_kernel_midpoint_no_go"),
                H("equal kernel midpoint no go"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Nonzero-coordinate equal-kernel obstruction from the actual six midpoint equations."))), DescribeRole.Theorem)
        )));
}
