using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedToleranceExtremeRatioCurvatureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Extreme-ratio curvature of the attained weighted inverse cost",
        H("Curvature as the critical parameter and tolerance ratio separate"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-anchor-share-extreme-ratio-saturation-curvature"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceExtremeRatioCurvature"
                    + ".weighted_anchor_share_extreme_ratio_saturation_curvature"),
                H("Curvature when the tolerance ratio and critical parameter have different scales"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix gamma > 0. Take scales 0 < t_n <= 1, tolerance ratios 0 < eta_n <= 1, "
                        + "and arbitrary interior "
                        + "shares p_n. For every index and interior share, let m_n be the value "
                        + "at any minimizer of the original weighted inverse cost over 0 < x < y <= 1 "
                        + "with weights (gamma eta_n^3 r, gamma eta_n^3 (1-r), gamma). "
                        + "The derivative is in the share at fixed t_n and eta_n. Write v_n "
                        + "for sqrt((1 - sqrt(1 - t_n))/2).")),
                    Paragraph(Text(
                        "If both t_n and eta_n/v_n tend to zero, -m_n''(p_n)/(gamma eta_n^3 v_n^4) "
                        + "tends to 4/3. If both v_n/eta_n and eta_n tend to zero, "
                        + "-m_n''(p_n)/(gamma eta_n^7) tends to (8/3) 2^(1/3). "
                        + "The first regime implies eta_n tends to zero. "
                        + "The second implies t_n tends to zero.")),
                    Paragraph(Text(
                        "The true minimizing ratio X_n divided by eta_n tends to 2^(1/3), "
                        + "and B_n = X_n E_n''(X_n)/gamma tends to 24. Put D_n = d_n'(X_n) "
                        + "for the discount slope in the ratio coordinate. In the first regime "
                        + "S_n = (X_n/v_n)^2 D_n tends to -8, and the exact curvature quotient "
                        + "is (eta_n/X_n)^3 S_n^2/B_n. In the second regime D_n tends to 8, "
                        + "and the exact quotient is (X_n/eta_n) D_n^2/B_n."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceJointSaturationCurvature"))
        ]));
}
