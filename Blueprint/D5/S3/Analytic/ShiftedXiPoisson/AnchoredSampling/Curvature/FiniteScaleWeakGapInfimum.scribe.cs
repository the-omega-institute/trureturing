using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class FiniteScaleWeakGapInfimumDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform relative bounds for the weak-gap infimum",
        H("Finite-scale weak-gap curvature across the radial threshold"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("finite-scale-weak-gap-infimum"),
                DeclarationHandle.Create(Curvature + "FiniteScaleWeakGapInfimum.finite_scale_weak_gap_infimum"),
                H("Finite-scale error for the normalized Hessian infimum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let ρ be the real root of the anchor cubic. Let Q be the infimum of the "
                        + "normalized directional Hessian at cap 0<c<1 over 0<u<v≤1 and "
                        + "Euclidean unit directions. Use weights (1,t⁵s,t⁵(1−s)) for t>0 "
                        + "and s∈[0,1]. Put z=min(1,ρ/c), W=(1−ρ/c)/t and L=|c−ρ|+t. "
                        + "For the threshold coefficients A,b,D, let P(W) be the infimum over "
                        + "y>0 of Ay²+b/y³+D((y−W)₊²−(−W)₊²). There exist C≥0 and η>0 "
                        + "such that for L<η, P(W)>0 and "
                        + "|(Q−diagonalCurvature(c,z))/(t²P(W))−1|≤CL.")),
                    Paragraph(Text(
                        "A fixed scalar trial bounds t²P(W) by a constant times L². A competing "
                        + "sample below this value has small anchor excess because the weighted "
                        + "gap contributions are nonnegative. Uniform anchor localization admits "
                        + "it to the local estimate, which controls the squares of the half-gap "
                        + "and the displacement of the mean from z. Their square roots bound the "
                        + "depth deficit by a constant times L. The constrained radial term "
                        + "dominates the scalar profile term at the same half-gap. Taking the "
                        + "infimum gives the lower comparison, and the feasible optimal-profile "
                        + "trial gives the upper comparison."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("finite-scale-weak-gap-localization"),
                DeclarationHandle.Create(
                    Curvature + "FiniteScaleWeakGapInfimum.finite_scale_weak_gap_localization"),
                H("Finite-scale localization of near-minimizing samples"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Use the same cap, weights, and sampling domain as for the infimum. Let "
                        + "H be the actual Hessian at depths u<v and unit direction d. Let y(W)>0 "
                        + "minimize the centered profile and put g=(v−u)/2, m=(u+v)/2, "
                        + "m*=1−t max(W,y(W)), and Δ=|c−ρ|+t+(H−Q)/(t²P(W)). "
                        + "For Δ sufficiently small, uniformly in the offset and weight split, "
                        + "|g/(t y(W))−1|+|m−m*|/(t y(W))≤C√Δ and "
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
