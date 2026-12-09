using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyWindowTraceSquareDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact second kernel moment of the physical Cauchy probability window.",
        H("Normalized Cauchy kernel square"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("physical-window-kernel-square"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/Fourier/CauchyWindowTraceSquare.physical_window_kernel_sq_integral"),
                H("Exact product-window integral"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every positive half-width A, let nu be physicalMeasure A, namely Lebesgue "
                        + "measure restricted to [-A,A] and scaled by 1/(2*A). Both the integral of "
                        + "1/(1+((x-y)/2)^2) and the integral of the squared modulus of "
                        + "(1-i*(x-y)/2)^(-1) against nu.prod nu equal "
                        + "2*arctan(A)/A - log(1+A^2)/A^2.")),
                    Paragraph(Text(
                        "Fubini and the arctangent primitive give the unnormalized row integral "
                        + "2*(arctan((x+A)/2)-arctan((x-A)/2)). The affine changes of variable "
                        + "and oddness of arctangent give the square integral as eight times "
                        + "the integral of arctangent from zero to A. Integration by parts "
                        + "evaluates this last integral as A*arctan(A)-log(1+A^2)/2. "
                        + "The two measure factors divide the square integral by 4*A^2. "
                        + "The complex squared norm is the real integrand pointwise."))),
                DescribeRole.Theorem))));
}
