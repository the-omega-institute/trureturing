using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;
internal sealed class RationalCPOrderSixExposureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "RationalCPOrderSixExposure", H("Actual copositive exposure and arc closure"), Blocks(
            Paragraph(Text("The finite stationary certificates are consumed by actual quadratic minima and real support masks. The explicit symmetric matrix is copositive, and every nonnegative zero is supported in a consecutive cyclic four-row arc.")),
            Describe.Lean(DescribeId.Create("mask-exists"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSixExposure.mask_exists"),
                H("Actual support mask"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every real six-vector has an exact mask of its positive coordinates."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("row-system"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSixExposure.row_system"),
                H("Actual stationary linear system"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The certificate coefficient matrix represents the actual support-constrained stationary equations."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("certificate-value"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSixExposure.certificate_value"),
                H("Exact stationary certificate evaluation"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The finite rational-pair elimination is attached to an arbitrary actual real stationary vector."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("stationary-certificate"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSixExposure.stationary_certificate"),
                H("Nonnegative stationary value and zero arc"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every feasible stationary multiplier is nonnegative; a zero value forces a consecutive arc."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("copositive"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSixExposure.copositive"),
                H("Complete actual copositivity"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The explicit six-by-six matrix is nonnegative on every real nonnegative vector."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("arc-of-zero"),
                DeclarationHandle.Create("D5/S3/LinearAlgebra/RationalCPOrderSixExposure.arc_of_zero"),
                H("Every actual nonnegative zero lies on an arc"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The zero-support classification holds for every nonnegative vector, without assuming a factorization."))), DescribeRole.Theorem)
        )));
}
