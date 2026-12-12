using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class FiniteScaleGapComparisonDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite-scale regularization of the inverse-cube Hessian",
        H("The gap component at collision"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("finite-scale-gap-comparison"),
                DeclarationHandle.Create(Curvature + "FiniteScaleGapComparison.finite_scale_gap_comparison"),
                H("Uniform bound on the regularized inner and outer mixture"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix 0<ρ<1. For 0<c<1 and 0<u<v≤1, write g=(v−u)/2 and E=|c−ρ|+1−u. "
                        + "Let Hₛ be the mixture of the inner-only and outer-only normalized line "
                        + "Hessians with weights s and 1−s. There exist C≥0 and η>0 such that for "
                        + "E<η, every s in [0,1] and every Euclidean unit direction d satisfy "
                        + "|g³Hₛ−b(1−(d₁+d₂)²/2)|≤CE, where "
                        + "b=(ρ²−2ρ+4)/(4(2−ρ)(1−ρ)).")),
                    Paragraph(Text(
                        "After multiplication by g³, the second derivative of the residue "
                        + "has a factor g² and the first derivative has a factor g. The "
                        + "remaining term is the residue times ((d₂−d₁)/2)². Both pure "
                        + "residues equal 2b at (ρ,1,1). Local operator norm bounds control "
                        + "the derivative terms uniformly over unit directions. Local "
                        + "Lipschitz bounds control the residue error. Convex averaging "
                        + "preserves the common estimate.")),
                    Paragraph(Text(
                        "The leading term is zero in the mean direction and equals b in "
                        + "the anti-diagonal direction. Combining the estimate with the "
                        + "anchor bound requires controlling the loss in the gap component "
                        + "by the retained mean-direction penalty and proving a matching "
                        + "upper bound for the weighted infimum."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "FixedCapWeakGap")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "MovingCapWeakGap"))
        ]));
}
