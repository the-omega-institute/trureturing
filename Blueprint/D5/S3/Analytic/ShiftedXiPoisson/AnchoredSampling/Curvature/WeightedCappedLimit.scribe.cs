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
                        + "For 0 < c ≤ 1, let F be the transformed weighted cost and let m(c) be the supremum "
                        + "of the real m for which F(a,b) − m(a² + b²)/2 is convex on 0 < a < b ≤ c. "
                        + "As c approaches zero from above, "
                        + "c to the fifth power times m(c) converges to a positive number.")),
                    Paragraph(Text(
                        "The limit is the minimum of the directional second derivative of the limiting rational "
                        + "cost at (u, 1), over 0 < u < 1 and directions with squared coordinates summing to one. "
                        + "At (u, v) the limiting cost is alpha times the sum of the reciprocals of the products "
                        + "u squared times v and u times v squared, plus beta divided by the product of u squared and (v - u), "
                        + "plus gamma divided by the product of v squared and (v − u). The minimum is attained. "
                        + "At every point with 0 < u < v < 1, every unit direction has curvature strictly above this limit.")),
                    Paragraph(Text(
                        "For 0 < c ≤ 1, write a = c u and b = c v and multiply the cost by c cubed on 0 < u < v ≤ 1. "
                        + "The rational expression extends smoothly to c = 0 near each point of this triangle. "
                        + "For 0 ≤ c ≤ 1, the inner weighted term bounds the unit "
                        + "directional second derivative below by 3 beta divided by the product of 8, u squared, and "
                        + "(v - u). This keeps every minimizer in one compact set separated from both singular "
                        + "edges. Uniform continuity there allows the minima to pass to the limit.")),
                    Paragraph(Text(
                        "The Hessian characterizes the modulus on the interior, and continuity supplies the "
                        + "closed cap edge. The limiting cost is homogeneous of degree negative three. Its "
                        + "directional second derivative scales with degree negative five. Positivity makes the "
                        + "curvature strictly decrease along each outward ray up to v = 1.")),
                    Paragraph(Text(
                        "Boyd and Vandenberghe, Convex Optimization, §3.1.4, gives the Hessian criterion "
                        + "on open convex domains. https://web.stanford.edu/~boyd/cvxbook/bv_cvxbook.pdf#page=85")),
                    Paragraph(Text(
                        "The factor-by-factor reciprocal estimate in the RH companion lemma lag_abs_term_le "
                        + "motivates bounding the normalized cost factors before combining them. "
                        + "https://github.com/the-omega-institute/riemann-hypothesis/blob/2692ad46c708b7f4e23f322c3d2f14d8d01e9a90/src/CompanionTheory/AutomorphicTheory/BesselWaveGrids/InterlacingGrids/LagSum.lean#L7"))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedOuterResidual"))
        ]));
}
