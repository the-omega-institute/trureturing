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
                        "In the first regime v_n tends to zero and eta_n = (eta_n/v_n) v_n. "
                        + "In the second v_n = (v_n/eta_n) eta_n tends to zero and "
                        + "t_n = 4 v_n^2 (1 - v_n^2). Both regimes give t_n and eta_n tending to zero.")),
                    Paragraph(Text(
                        "At share p_n the outer minimizing coordinate is 1. Write X_n for the "
                        + "first coordinate, E_n(x) for the same cost evaluated at (x, 1) "
                        + "with p_n fixed, and d_n(x) for discount(t_n, x). The minimizer expansion "
                        + "gives X_n/eta_n tending to 2^(1/3). The normalized Hessian "
                        + "B_n = X_n E_n''(X_n)/gamma tends to 24. For D_n = d_n'(X_n), "
                        + "the exact negative share curvature is gamma^2 eta_n^6 D_n^2/E_n''(X_n). "
                        + "The slope is (8 - 2 t_n) times the difference of "
                        + "(1 - v_n^2)/(1 - X_n)^2 and t_n/(4 X_n^2). "
                        + "In the first regime S_n = (X_n/v_n)^2 D_n tends to -8, and the exact "
                        + "quotient is (eta_n/X_n)^3 S_n^2/B_n. In the second regime D_n tends to 8, "
                        + "and the exact quotient is (X_n/eta_n) D_n^2/B_n.")),
                    Paragraph(Text(
                        "Two analytic boundary examples use gamma = 1 and p_n = 1/2. "
                        + "With t_n = 1 and eta_n = 1/(n+1), the optimizer expansion gives "
                        + "X_n/eta_n tending to 4^(1/3). The Hessian and slope formulas give "
                        + "B_n tending to 9 and S_n tending to -3, so the first quotient tends to 1/4. "
                        + "With t_n = 1/(n+1) and constant eta = (2/9)^(1/3), the endpoint formula "
                        + "at t = 0 divided by 8 is (1 + eta^3/2)/(1-x) + eta^3 (x^(-2) + x^(-1)). "
                        + "It is strictly convex with derivative zero at 1/2. Its derivative "
                        + "has opposite signs at nearby brackets, which persist for small positive t. "
                        + "The unique minimizer lies between the brackets, so X_n tends to 1/2, "
                        + "D_n tends to 32 and E_n''(X_n) tends to 1024/3. "
                        + "The second quotient tends to 3/eta. These examples use the exact "
                        + "cost and derivative formulas. Their boundary limits are checked analytically."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceJointSaturationCurvature"))
        ]));
}
