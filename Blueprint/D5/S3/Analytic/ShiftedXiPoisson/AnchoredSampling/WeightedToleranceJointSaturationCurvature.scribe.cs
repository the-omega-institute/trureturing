using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedToleranceJointSaturationCurvatureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Joint small-scale curvature of the attained weighted inverse cost",
        H("Exact limits near the saturation tie"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-anchor-share-joint-saturation-curvature"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceJointSaturationCurvature"
                    + ".weighted_anchor_share_joint_saturation_curvature"),
                H("The normalized negative share curvature tends to 8/27"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix gamma > 0. Take any natural-number-indexed sequences with scales "
                        + "0 < t_n <= 1 tending to zero, tolerances 0 < eta_n <= 1, and shares "
                        + "0 < p_n < 1. Set v_n = sqrt((1 - sqrt(1 - t_n))/2), "
                        + "K = threshold, and delta_n = 1 - eta_n^3 K(v_n). "
                        + "Suppose delta_n is nonzero at every index and tends to zero. "
                        + "For every index n and every interior share r, choose a minimizer "
                        + "of the original weighted inverse cost over 0 < x < y <= 1 with "
                        + "weights (gamma eta_n^3 r, gamma eta_n^3 (1 - r), gamma). "
                        + "Write m_n(r) for its attained value.")),
                    Paragraph(Text(
                        "The negative second share derivative -m_n''(p_n), divided by "
                        + "gamma v_n^7 delta_n^2, tends to 8/27. Dividing it by "
                        + "gamma t_n^(7/2) delta_n^2 gives the limit 1/432. "
                        + "The shares, the signs of the defects, and the relative rates of "
                        + "convergence of the scales and defects are unrestricted within these hypotheses.")),
                    Paragraph(Text(
                        "The minimizing ratio X_n and the critical ratio c_n = v_n/(1 + v_n) "
                        + "both tend to one after division by v_n. At any sequence of points "
                        + "in their connecting segments, v_n times the endpoint cost Hessian "
                        + "divided by gamma tends to 24, and v_n times the discount Hessian "
                        + "tends to 16. The endpoint gradient equals zero at X_n and equals "
                        + "C_n delta_n at c_n, where C_n/gamma tends to 8. The discount "
                        + "gradient equals zero at c_n.")),
                    Paragraph(Text(
                        "The two exact mean-value identities give limits -1/3 for "
                        + "(X_n - c_n)/(v_n delta_n) and -16/3 for the discount gradient "
                        + "at X_n divided by delta_n. Stationarity cancels the depth-coordinate "
                        + "Jacobian in the exact curvature formula. The normalized inner weight "
                        + "gamma eta_n^3/(gamma v_n^3) tends to 1/2, so the coefficient is "
                        + "(1/2)^2 (16/3)^2 / 24. The identity "
                        + "t_n = 4 v_n^2 (1 - v_n^2) gives the scale-normalized limit."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceCrossover")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceExpansion")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceNearSharp")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceSaturation")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceSaturationCurvatureRate")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceShareCurvature"))
        ]));
}
