using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.Fourier;

internal sealed class CauchyCompoundSharpnessDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Analytic/Fourier/CauchyCompoundSharpness.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The exact curvature infimum and common closed-interval chord modulus of the continued Cauchy determinant.",
        H("Sharp log curvature of the continued Cauchy compound"),
        Blocks(
            Entry("compactMean_base_fourth_pos", "Positivity of the base fourth moment",
                "In every positive dimension the fourth power sum and squared Vandermonde are "
                + "positive on the open ordered unit chamber. The chamber has positive volume, "
                + "and the base normalizer is positive."),
            Entry("continuedCauchyCompound_minimizing_iff", "Characterization of minimizing sequences",
                "The quantitative curvature gap bounds the sum of squared reciprocal offsets. "
                + "If the curvature tends to its floor, each offset vanishes and each outer "
                + "coordinate deficit is bounded by the sum of its paired deficits. This forces "
                + "both outer tuples to converge to the upper endpoint and the parameter to "
                + "converge to zero. Conversely, the means in the curvature formula are jointly "
                + "continuous in the two offset arrays near zero by compact domination on the "
                + "closed unit cube. The paired score vanishes there and the Hessian is the "
                + "base second power sum multiplied by twice the dimension over (N + m) squared. "
                + "https://github.com/the-omega-institute/trureturing-books/issues/10057#issuecomment-7676524711"),
            Entry("continuedCauchyCompound_recovery", "Strictly ordered recovery sequence",
                "Take identical outer tuples whose coordinates are m minus a positive step "
                + "times the distance in the index from k. The step is m/((k + 1)(n + 1)). "
                + "Every tuple lies in the open ordered chamber, and the curvatures at the "
                + "interior parameter zero converge to the evaluated floor."),
            Entry("continuedCauchyCompound_curvature_sInf", "Exact curvature infimum",
                "The strict pointwise gap gives a lower bound for the whole closed parameter "
                + "interval and both open ordered chambers. The interior recovery sequence "
                + "proves that every lower bound lies at or below "
                + "k²(3k² − 1)/((4k² − 1)(N + m)²)."),
            Entry("continuedCauchyCompound_strictConvexOn", "Strict chords on the closed interval",
                "For fixed ordered outer tuples, subtracting half the curvature floor times "
                + "the parameter squared leaves a continuous function on the closed interval "
                + "with strictly positive second derivative in its interior."),
            Entry("continuedCauchyCompound_chordModulus_isGreatest", "Optimal common chord modulus",
                "Any common modulus for weak chords makes the derivative of each shifted log "
                + "kernel monotone. Its derivative at zero is therefore nonnegative, so the "
                + "modulus is bounded by each recovery curvature and hence by their limit."))));

    private static DocumentBlock Entry(string name, string title, string body) => Describe.Lean(
        DescribeId.Create(name.ToLowerInvariant().Replace('_', '-')),
        DeclarationHandle.Create(Prefix + name),
        H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(body))), DescribeRole.Theorem);
}
