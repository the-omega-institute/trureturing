using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilLimitingKernelDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Polynomial/DencilLimitingKernel.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two-term secant bound for Dencil's limiting correlation kernel.",
        H("The secant of Dencil's limiting kernel"),
        Blocks(
            Paragraph(Text(
                "The kernel in equation (20.4) of arXiv:2612.04540v1 is "
                + "Kₛ(x) = (1−s²)/(1−2sx+s²)². For 0 ≤ s ≤ 1 and −1 < x < 1, "
                + "write ξ = x+1 and b = 2sξ/(1+s)². Then 0 ≤ b < 1.")),
            Node("limitingKernel_secant_lower", "Two-term kernel secant bound",
                "For 0 ≤ s ≤ 1 and −1 < x < 1, the secant (Kₛ(x)−Kₛ(−1))/(x+1) "
                + "is at least [4s(1−s²)/(1+s)⁶][1+3s(x+1)/(1+s)²]. This follows from "
                + "(2−b)−(2+3b)(1−b)² = b²(4−3b) ≥ 0."),
            Node("hasSum_limitingKernel", "Chebyshev kernel sum",
                "For 0 ≤ s < 1 and sin θ ≠ 0, the series with terms "
                + "(k+1)s^k Uₖ(cos θ) sums to Kₛ(cos θ). Taking the imaginary part of "
                + "exp(iθ)/(1−s exp(iθ))² and dividing by sin θ gives the rational kernel."),
            Node("limitingCorrelationIntegral_secant_lower", "Integrated secant bound",
                "For 0 < t < 1 and −1 < x < 1, the secant of the integral in (20.4) "
                + "is at least the integral of the pointwise lower bound with the same weight and "
                + "normalization. The weight is s^(−t)(1−s)^(1+t)(1−(1−s)^(1+t))/s. "
                + "Bernoulli's inequality bounds the last quotient by 1+t, so s^(−t) "
                + "controls integrability at zero."))));

    private static DocumentBlock Node(string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create("dencil-limiting-kernel-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(statement))), DescribeRole.Theorem);
}
