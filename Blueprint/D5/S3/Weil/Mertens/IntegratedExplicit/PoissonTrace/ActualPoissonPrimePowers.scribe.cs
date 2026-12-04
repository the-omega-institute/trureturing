using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace;

internal sealed class ActualPoissonPrimePowersDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/ActualPoissonPrimePowers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At every positive Poisson width the actual zero trace has exact derivative jumps at the logarithms of prime powers.",
        H("Prime-power activations of the complete Poisson trace"),
        Blocks(
            Describe.Lean(DescribeId.Create("all-prime-power-responses"),
                DeclarationHandle.Create(Module + ".primePowerResponse"),
                H("The sum of causal responses"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For width eta and lag t the response is the sum over n of the von Mangoldt weight "
                    + "Lambda(n)/sqrt(n) times sinh(eta*max(0,t-log(n)))/eta. If N exceeds exp(t), "
                    + "every term with index at least N is zero throughout some neighborhood of t."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("poisson-prime-power-classification"),
                DeclarationHandle.Create(Module + ".classify"),
                H("Exact differentiability and jump sizes"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "For every positive width, subtracting the full causal response leaves a smooth "
                        + "function at every positive lag. The trace is differentiable precisely off the "
                        + "logarithms of prime powers. At log(p^k), both one-sided derivatives exist "
                        + "and the right derivative exceeds the left by log(p)/sqrt(p^k).")),
                    Paragraph(Text(
                        "The frozen riemannHypothesis theorem in D5.S3.Zeros.GRH places each actual zero "
                        + "occurrence on the critical line and supplies the arithmetic width-one-half "
                        + "cosine identity. A fixed finite Mangoldt prefix is valid locally. The spectral "
                        + "correction and the difference of causal responses at the two widths each have "
                        + "two continuous derivatives. Subtracting their resolvent equations leaves a "
                        + "smooth forcing term, so the background is smooth on the full positive half-line.")),
                    Paragraph(Text(
                        "At any positive lag, at most one index with nonzero Mangoldt weight can activate. "
                        + "Its causal factor has left derivative zero and right derivative one. Every other "
                        + "factor in the finite prefix is differentiable there. The formulas concern the "
                        + "full unnormalized spectrum at positive lag. In measured means, subtracting the "
                        + "background requires calibration and finite truncation or sampling requires an "
                        + "error bound relative to the full trace."))),
                DescribeRole.Theorem))));
}
