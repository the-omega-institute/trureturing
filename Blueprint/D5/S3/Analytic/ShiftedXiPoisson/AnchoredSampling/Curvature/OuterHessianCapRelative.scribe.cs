using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class OuterHessianCapRelativeDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/OuterHessianCapRelative";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Compare the normalized outer directional Hessian with its cap-zero limit",
        H("Uniform relative cap estimate for the outer Hessian"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("normalized-outer-hessian-relative"),
                DeclarationHandle.Create(Module + ".normalized_outer_hessian_relative"),
                H("One bound covers every positive gap and direction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let O_c be the normalized unit outer cost at cap c and let "
                        + "O_0(u,v) = 1/[v²(v − u)]. Fix an upper cap b < 1. For 0 ≤ c ≤ b and 0 ≤ u < v ≤ 1, "
                        + "write H_c for the second derivative along an arbitrary direction "
                        + "through (u,v). There is a nonnegative constant C such that "
                        + "|H_c − H_0| ≤ Ccv H_0. The constant depends on b and is uniform over the cap, "
                        + "the depth pair, and the direction.")),
                    Paragraph(Text(
                        "Factor O_c as (1 + cV_c) O_0. The denominators of V_c stay positive "
                        + "on the closed cap and depth box, including repeated depths. "
                        + "Compactness bounds V_c and its first two depth derivatives there. "
                        + "Along a line, the logarithmic second derivative of O_0 is "
                        + "2(y/v)² + ((y − x)/(v − u))². For unit directions, this controls the cost by its "
                        + "directional Hessian and bounds the square of the first derivative "
                        + "by the cost times the Hessian. Applying the product rule gives the "
                        + "relative estimate for unit directions. Rescale the depths by v so the outer depth is one. "
                        + "This changes the cap to cv and multiplies both Hessians by v⁻⁵ when scaling back. "
                        + "Quadratic homogeneity in the direction extends the bound to every direction.")),
                    Paragraph(Text(
                        "At c = v = 1 and direction (1,0), put g = 1 − u. The outer cost "
                        + "on the line of varying u is 1 + 3/g² at c = 1 and 1/g at c = 0. "
                        + "Their second derivatives are 18/g⁴ and 2/g³. The relative "
                        + "error is 9/g − 1, which diverges at collision. Hence a uniform "
                        + "bound over caps up to and including one is impossible."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedCappedLimit")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureOuterCurvatureLimit")),
        ]));
}
