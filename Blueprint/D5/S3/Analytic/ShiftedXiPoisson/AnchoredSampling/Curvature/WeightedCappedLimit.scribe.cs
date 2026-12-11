using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class WeightedCappedLimitDocument : IScribeDocumentDefinition
{
    private const string Module =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/WeightedCappedLimit";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Identify the limiting coefficient of optimal capped curvature",
        H("The limiting optimal curvature on the cap edge"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-capped-curvature-limit"),
                DeclarationHandle.Create(Module + ".weighted_capped_curvature_limit"),
                H("The optimal curvature has an attained positive limiting coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix nonnegative anchor and outer weights alpha and gamma and positive inner weight beta. "
                        + "Let m(c) be the supremum of the Euclidean curvature moduli of the transformed cost "
                        + "on the triangle 0 < a < b <= c. As c approaches zero from above, "
                        + "c to the fifth power times m(c) converges to a positive number.")),
                    Paragraph(Text(
                        "The limit is the minimum of the directional second derivative of the limiting rational "
                        + "cost at (u, 1), over 0 < u < 1 and directions with squared coordinates summing to one. "
                        + "At (u, v) the limiting cost is alpha times the sum of the reciprocals of the products "
                        + "u squared times v and u times v squared, plus beta divided by the product of u squared and (v - u), "
                        + "plus gamma divided by the product of v squared and (v - u). The minimum is attained.")),
                    Paragraph(Text(
                        "For positive c, write a = c u and b = c v and multiply the cost by c cubed. The rational "
                        + "expression extends smoothly to c = 0 near each legal point. The inner weighted term bounds the unit "
                        + "directional second derivative below by 3 beta divided by the product of 8, u squared, and "
                        + "(v - u). This keeps every minimizer in one compact set separated from both singular "
                        + "edges. Uniform continuity there allows the minima to pass to the limit.")),
                    Paragraph(Text(
                        "The Hessian characterizes the modulus on the interior, and continuity supplies the "
                        + "closed cap edge. The limiting cost is homogeneous of degree negative three. Its "
                        + "directional second derivative scales with degree negative five, so the minimum "
                        + "can be attained at v = 1."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterResidual"))
        ]));
}
