using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilKernelErrorDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Integrated beta remainder and radial bounds for Dencil's smooth kernel.",
        H("Error in Dencil's smooth beta kernel"),
        Blocks(
            Paragraph(Text(
                "Use the beta normalization of Section 20.1 of arXiv:2612.04540v1. "
                + "Write k = n−2, d = (k+1)/(k+1+t), and η(R) = g(R) − d(1+R)^(t−1). "
                + "All complex powers are principal powers.")),
            Describe.Lean(
                DescribeId.Create("dencil-beta-error-integrated-derivative"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Polynomial/DencilKernelError.normalizedBetaError_eq_integral"),
                H("Integrated derivative under the beta density"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For 0 < t < 1 and Re R ≥ 0, η(R) is d/(1+R) times the "
                    + "Beta(k+1+t, 1−t) expectation of tR ∫₁^(1/y) (1+aR)^(t−1) da. "
                    + "The inner integral comes from differentiating (1+aR)^t in a. "
                    + "Centering by (1+R)^t gives the stated remainder, including at R = 0."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("dencil-beta-error-half-plane-bound"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Polynomial/DencilKernelError.norm_normalizedBetaError_le"),
                H("Pointwise bound on the right half-plane"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For k > 0, put ε = (1−t)/k. The error has modulus at most "
                    + "ε|R|/|1+R| on the closed right half-plane. Along the inner integral "
                    + "|1+aR| ≥ 1, so the principal power of exponent t−1 has modulus at most one. "
                    + "The beta expectation of 1/y−1 is (1−t)/(k+t), by the ratio of shifted "
                    + "beta masses."))), DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("dencil-beta-error-radial-bounds"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Polynomial/DencilKernelError.norm_radial_normalizedBetaError_le"),
                H("Weighted radial bounds"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "For |r| = 1 and Re r ≥ a ≥ 0, put b = a/(1+a). On 0 ≤ s ≤ 1, "
                    + "the bound for |η(sr)| is ε(s−bs²), since |1+sr| ≥ 1+as. "
                    + "Integration against 1, 1−s, and s gives the constants "
                    + "1/2−b/3, 1/6−b/12, and 1/3−b/4, respectively, each multiplied by ε. "
                    + "At a = 1/2 the constants are 7/18, 5/36, and 1/4. "
                    + "At a = 0 they are 1/2, 1/6, and 1/3."))), DescribeRole.Theorem))));
}
