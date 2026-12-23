using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilLimitingCorrelationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Polynomial/DencilLimitingCorrelation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Dencil's analytic limiting correlation equals the source-weight integral.",
        H("Dencil's limiting correlation integral"),
        Blocks(
            Paragraph(Text(
                "In equation (20.4) of arXiv:2612.04540v1, the limiting radial function "
                + "is g∞(R) = (1+R)^(t−1). Put a = 1+t and P(z) = (1−z)^a, using "
                + "principal powers. Then P″(−R) = at g∞(R) where 1+R is in the slit plane. "
                + "The source takes z = −exp(−iu) and x = −cos u. Equivalently z = exp(iθ) "
                + "and x = cos θ with θ = π−u.")),
            Node("limitingCoeff_beta", "Beta moments of the binomial coefficients",
                "For 0 < t < 1 and k ≥ 0, the coefficient qₖ₊₂ of P is "
                + "sin(πt) B(k+1−t,2+t)/π. Gamma reflection gives the initial coefficient "
                + "and Gamma recurrence gives the consecutive ratio (k+1−t)/(k+3)."),
            Node("summable_weighted_limitingCoeff", "Summability of the weighted moments",
                "For 0 < t < 1 the nonnegative terms (k+1)qₖ₊₂ are summable. "
                + "Summing the differentiated geometric majorant against "
                + "s^(−t)(1−s)^(1+t) gives the integrable density s^(−t)(1−s)^(t−1)."),
            Node("limitingLag_eq_moment", "The signed lag as a moment",
                "For 0 < t < 1 and k ≥ 0, the signed lag a qₖ₊₂ − Σⱼ≥₀ qⱼ₊₂ qⱼ₊ₖ₊₃ "
                + "is sin(πt)/π times the moment of order k of the weight "
                + "s^(−t)(1−s)^(1+t)[1−(1−s)^a]/s. The binomial series gives the bracketed "
                + "difference quotient after summing the coefficient products under the integral."),
            Node("hasSum_limitingLag", "Summation against the Chebyshev kernel",
                "For 0 < t < 1 and sin θ ≠ 0, the signed lags multiplied by "
                + "(k+1)Uₖ(cos θ)/(ta²) sum to the integral in (20.4). The Chebyshev factor "
                + "has absolute value at most 1/|sin θ|, and the difference quotient in "
                + "the weight is at most a. These bounds justify the integral interchange."),
            Node("hasSum_limitingCoeff_derivative", "Binomial derivative on the closed disk",
                "For 0 < t < 1 and |z| ≤ 1, the differentiated binomial series sums to "
                + "−a(1−z)^t. The weighted coefficient bound gives uniform convergence "
                + "on the closed disk, so the identity extends there by continuity."),
            Node("analyticLimitingCorrelation_eq_integral", "Analytic correlation integral",
                "For 0 < t < 1 and sin θ ≠ 0, let F = P−1 at z = exp(iθ). "
                + "The quotient −Im(zF′ conjugate(F))/(ta² sin θ) equals the integral "
                + "in (20.4) at x = cos θ. Absolute convergence permits pairing the "
                + "coefficient products by positive lag. In particular this applies to 0 < u < π."),
            Node("tendsto_analyticLimitingCorrelation_endpoint", "Removable endpoint at x = −1",
                "For 0 < t < 1 the quotient at θ = π−u tends to the integral at x = −1 "
                + "as u tends to zero through nonzero values. Near x = −1 the rational "
                + "kernel is bounded by one on the integration interval. Dominated convergence "
                + "gives continuity of the integral there, which determines the value of the "
                + "removable angular quotient."))));

    private static DocumentBlock Node(string name, string title, string statement) =>
        Describe.Lean(
            DescribeId.Create("dencil-limiting-correlation-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(statement))), DescribeRole.Theorem);
}
