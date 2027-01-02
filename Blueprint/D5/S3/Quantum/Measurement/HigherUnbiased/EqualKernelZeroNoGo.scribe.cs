using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Measurement.HigherUnbiased;

internal sealed class EqualKernelZeroNoGoDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Measurement/HigherUnbiased/EqualKernelZeroNoGo.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "EqualKernelZeroNoGo", H("Equal Kernel Zero No Go"), Blocks(
            Paragraph(Text("Actual scalar-zero equal-kernel midpoint obstruction via exact projection norm and signed circulant determinant.")),
            Describe.Lean(DescribeId.Create("zero-projection-norm-identity"), DeclarationHandle.Create(Prefix + "zero_projection_norm_identity"),
                H("zero projection norm identity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Exact norm identity for the three projected coordinates in the scalar-zero case."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("zero-projection-uniform"), DeclarationHandle.Create(Prefix + "zero_projection_uniform"),
                H("zero projection uniform"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("zero projection uniform."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("row-col-circulant"), DeclarationHandle.Create(Prefix + "row_col_circulant"),
                H("row col circulant"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A three-by-three real matrix with equal row/column sums and the midpoint complementary-pair identities has a circulant form."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("circulant-det-sign"), DeclarationHandle.Create(Prefix + "circulant_det_sign"),
                H("circulant det sign"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("circulant det sign."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("equal-kernel-zero-midpoint-no-go"), DeclarationHandle.Create(Prefix + "equal_kernel_zero_midpoint_no_go"),
                H("equal kernel zero midpoint no go"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Scalar-zero literal equal-kernel contradiction."))), DescribeRole.Theorem)
        )));
}
