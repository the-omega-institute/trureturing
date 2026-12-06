using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class ExponentialWindowComparisonDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Fourier/ExponentialWindowComparison.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exponential spectral weights compare normalized Cauchy kernel norms.",
        H("Exponential weights on the unit window"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("operator-action"),
                DeclarationHandle.Create(Prefix + "windowOperator_apply"),
                H("Cauchy integral on the unit window"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The bounded operator on complex L2 with measure dx/2 on [-1,1] acts almost everywhere by integrating the kernel (1-i*A*(x-y)/2)^(-1) against that measure."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("spectral-norm"),
                DeclarationHandle.Create(Prefix + "spectralWindowValue_eq_norm"),
                H("Fourier energy and operator norm"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For A > 0, the norm equals the supremum over unit vectors of the positive-frequency Fourier energies weighted by the exponential density of rate 2/A. The Laplace representation of the kernel and Fubini give its positive quadratic form."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("strict-comparison"),
                DeclarationHandle.Create(Prefix + "window_operator_strict_comparison"),
                H("Strict norm comparison"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For 0 < A < B, multiplying the norm at A by A/B gives a strict lower bound on the norm at B, and the norm at A gives a strict upper bound. The Fourier profiles are bounded by one and have total integral pi by Plancherel. Comparing the exponential weights away from zero gives the lower bound. The mixture identity for exponential densities and the integral bound on translated profiles give the upper bound."))),
                DescribeRole.Theorem))));
}
