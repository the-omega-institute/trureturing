using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class FiniteScaleWeightedComparisonDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite-scale control of the weighted Hessian",
        H("Directional lower bound and an optimal-profile trial"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("finite-scale-weighted-comparison"),
                DeclarationHandle.Create(Curvature + "FiniteScaleWeightedComparison.finite_scale_weighted_comparison"),
                H("Bounds for the full normalized weighted line Hessian"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let ρ be the real root of the anchor cubic. For 0<c<1 and feasible "
                        + "depths (m−g,m+g) with g>0, subtract the pure-anchor anti-diagonal "
                        + "curvature at repeated depth z=min(1,ρ/c). Use weights (1,εs,ε(1−s)), ε≥0, s∈[0,1], "
                        + "and Euclidean unit direction d. Write E=|c−ρ|+1−(m−g) and "
                        + "R=(m−ρ/c)²−(z−ρ/c)². For some C≥0, κ>0 and η>0, if E<η "
                        + "and the centered Hessian H satisfies H≤κ/4, then "
                        + "H≥(1−CE)(Ag²+DR+εb/g³)+(κ/2)(d₁+d₂)². The coefficients "
                        + "A, D and b are the anchor, radial and gap coefficients at (ρ,1).")),
                    Paragraph(Text(
                        "Each pure gap contribution is nonnegative. A low centered Hessian bounds "
                        + "both the squared mean component and the weighted gap contribution. "
                        + "The regularized gap estimate then bounds the coefficient of the "
                        + "directional loss. At most half the anchor mean penalty is needed "
                        + "to absorb this loss.")),
                    Paragraph(Text(
                        "For ε=t⁵, t>0, let W=(1−ρ/c)/t and let y(W) be the positive "
                        + "minimizer of the centered scalar profile, with minimum P(W). "
                        + "Take g=t·y(W), m=1−t·max(W,y(W)), and the unit anti-diagonal. "
                        + "There are C′≥0 and η′>0 such that when |c−ρ|+t<η′ the trial "
                        + "is feasible and H≤(1+C′(|c−ρ|+t))t²P(W), uniformly over s. "
                        + "The bound on y(W) controls E across all offsets, and the trial "
                        + "radial difference and inverse cube scale exactly. A uniform lower "
                        + "bound for the infimum requires control of samples outside the local "
                        + "window."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FiniteScaleAnchorComparison")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FiniteScaleRadialComparison")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FiniteScaleGapComparison")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "ProfileHalfGap"))
        ]));
}
