using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class FiniteScaleWeakGapLocalizationDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite-scale localization of weak-gap Hessian samples",
        H("Finite-scale weak-gap curvature across the radial threshold"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("finite-scale-weak-gap-localization"),
                DeclarationHandle.Create(
                    Curvature + "FiniteScaleWeakGapLocalization.finite_scale_weak_gap_localization"),
                H("Finite-scale localization of near-minimizing samples"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let ρ be the real root of the anchor cubic. Use cap 0<c<1 and weights "
                        + "(1,t⁵s,t⁵(1−s)) with t>0 and s∈[0,1]. Let Q be the infimum of the "
                        + "normalized Hessian over 0<u<v≤1 and Euclidean unit directions. Set "
                        + "z=min(1,ρ/c), W=(1−ρ/c)/t, and L=|c−ρ|+t. For the threshold "
                        + "coefficients A,b,D, let P(W)>0 be the minimum of the profile "
                        + "Ay²+b/y³+D((y−W)₊²−(−W)₊²) over y>0, attained at y(W). "
                        + "For L sufficiently small there is a uniform C₀≥0 with "
                        + "|(Q−diagonalCurvature(c,z))/(t²P(W))−1|≤C₀L.")),
                    Paragraph(Text(
                        "At any admissible sample with Hessian H and unit direction d, set "
                        + "g=(v−u)/2, m=(u+v)/2, m*=1−t max(W,y(W)), and "
                        + "Δ=L+(H−Q)/(t²P(W)). For Δ sufficiently small there is a uniform C≥0 "
                        + "with |g/(t y(W))−1|+|m−m*|/(t y(W))≤C√Δ and "
                        + "(d₁+d₂)²/(t²P(W))≤CΔ.")),
                    Paragraph(Text(
                        "The local lower estimate retains the scalar profile excess, the radial "
                        + "loss from projecting ρ/c onto m≤1−g, and the direction penalty. "
                        + "The finite-scale infimum bound budgets their sum. Scalar stability "
                        + "controls the relative half-gap. The radial loss has both a squared "
                        + "displacement term and a linear term proportional to the distance of ρ/c "
                        + "above the cap. This linear term controls the mean when the optimizer "
                        + "tends to zero far below the threshold. The projection varies at most "
                        + "by the change in half-gap, which transfers the bound to m*."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FiniteScaleWeightedComparison")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FixedCapAnchorRadial")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "ProfileHalfGap")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "RelativeProfileStability"))
        ]));
}
