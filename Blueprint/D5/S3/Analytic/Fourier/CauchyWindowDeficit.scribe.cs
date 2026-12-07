using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyWindowDeficitDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Fourier/CauchyWindowDeficit.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Explicit error bounds for the continuous Cauchy-window gain.",
        H("The deficit at finite window width"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("wide-window-deficit"),
                DeclarationHandle.Create(Prefix + "physical_window_operator_deficit"),
                H("Explicit deficit on the physical window"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For A > 0, let L(A) be the operator norm of the kernel (1-i*(x-y)/2)^(-1) on complex L2 of [-A,A] with measure dx/(2*A). For each natural number n >= 1, the deficit 2*pi - A*L(A) is at least 2*pi - A*(1 - exp(-2*pi/A)) and at most 8*pi*n/A + 8*(1/4)^n.")),
                    Paragraph(Text(
                        "The lower bound compares a Fourier density of height at most one and mass pi with the indicator of [0,pi]. The upper bound controls a truncated Gaussian by Plancherel and pairs the two sides of its frequency band after modulation. Dilation preserves the operator norm and transfers both bounds to the physical window."))),
                DescribeRole.Theorem))));
}
