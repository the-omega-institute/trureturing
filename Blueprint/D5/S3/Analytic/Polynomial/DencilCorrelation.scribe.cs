using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Polynomial;

internal sealed class DencilCorrelationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Polynomial/DencilCorrelation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The signed Chebyshev correlation and its unnormalized radial beta expansion.",
        H("Dencil's signed finite correlation"),
        Blocks(
            Paragraph(Text(
                "In Sections 19 and 20.1 of arXiv:2612.04540v1, P is the terminating polynomial "
                + "and F = P − 1. For z = −exp(−iu) = exp(i(π−u)), the product zF′(z)conj(F(z)) "
                + "expands over the positive-degree coefficient pairs. The diagonal terms "
                + "have zero imaginary part. For i > j, the pair of orders contributes "
                + "(i−j)cᵢcⱼ sin((i−j)(π−u)). Grouping by k = i−j gives the negative of the "
                + "signed lag βₖ multiplied by k and the corresponding sine. The second-kind "
                + "Chebyshev identity turns that sine into Uₖ₋₁(−cos u) sin u.")),
            Node("sin_mul_Q_eq_neg_im_correlation", "Signed correlation with the sine factor",
                "For every real α and u and every natural n, "
                + "sin(u)Qα,n(−cos u) = −Im(zF′(z)conj(F(z)))."),
            Node("Q_eq_neg_im_correlation", "Signed correlation on the interior arc",
                "For 0 < u < π, sin u is positive and Qα,n(−cos u) equals "
                + "−Im(zF′(z)conj(F(z)))/sin u."),
            Node("Q_eq_radialBetaCorrelation", "Unnormalized radial beta correlation",
                "Let 0 < t < 1, m be odd, n = m+2, and 0 < u < π. Set r = exp(−iu), "
                + "A = normalizer(1+t,n) and C = At(m+1)/((m+1+t)B(1−t,m+1+t)), where "
                + "B with two arguments is the beta integral. The two kernels L and R are "
                + "the unnormalized left and right beta integrals divided by 1+z, with the "
                + "right kernel also carrying the principal factor z^(m+1+t). For each of "
                + "the weights w₁(s) = 1 and w₂(s) = 1−s, write Bⱼ = A + rC∫₀¹ wⱼ(s)L(sr) ds "
                + "and Hⱼ = rC∫₀¹ wⱼ(s)R(sr) ds. Then Q₁₊ₜ,ₙ(−cos u) equals "
                + "[−Im(B₁ conj(B₂)) + Im(H₁ conj(B₂) − H₂ conj(B₁)) − Im(H₁ conj(H₂))]/sin u. "
                + "Both weighted radial kernels are integrable on the closed interval. "
                + "The radial identities give zF′(z) = r(B₁−H₁) and F(z) = r(B₂−H₂), "
                + "and r conj(r) = 1."))));

    private static DocumentBlock Node(string name, string title, string statement) =>
        Describe.Lean(DescribeId.Create("dencil-correlation-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(statement))), DescribeRole.Theorem);
}
