using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedToleranceJointSaturationCurvatureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Joint small-scale curvature of the attained weighted inverse cost",
        H("Exact curvature factorization near the saturation tie"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-anchor-share-joint-saturation-curvature"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceJointSaturationCurvature"
                    + ".weighted_anchor_share_joint_saturation_curvature"),
                H("The two curvature coefficients tend to 8/27 and 1/432"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix gamma > 0. Take any natural-number-indexed sequences with scales "
                        + "0 < t_n <= 1 tending to zero, tolerances 0 < eta_n <= 1, and shares "
                        + "0 < p_n < 1. Set v_n = sqrt((1 - sqrt(1 - t_n))/2), "
                        + "K = threshold, and delta_n = 1 - eta_n^3 K(v_n). "
                        + "Suppose delta_n tends to zero, allowing exact ties at any indices. "
                        + "For every index n and every interior share r, choose a minimizer "
                        + "of the original weighted inverse cost over 0 < x < y <= 1 with "
                        + "weights (gamma eta_n^3 r, gamma eta_n^3 (1 - r), gamma). "
                        + "Write m_n(r) for its attained value.")),
                    Paragraph(Text(
                        "There are coefficient sequences A_n tending to 8/27 and B_n tending "
                        + "to 1/432. For all sufficiently large n, -m_n''(p_n) equals both "
                        + "gamma v_n^7 delta_n^2 A_n and gamma t_n^(7/2) delta_n^2 B_n. "
                        + "At every exact tie in this tail, the curvature is zero. If delta_n is "
                        + "eventually nonzero, both scale factors are eventually nonzero, so "
                        + "cancellation gives the quotient limits 8/27 and 1/432, respectively. "
                        + "The interior shares, the signs of the defects, and the relative rates "
                        + "of convergence of the scales and defects are unrestricted.")),
                    Paragraph(Text(
                        "The minimizing ratio X_n and the critical ratio c_n = v_n/(1 + v_n) "
                        + "both tend to one after division by v_n. At any sequence of points "
                        + "in their connecting segments, v_n times the endpoint cost Hessian "
                        + "divided by gamma tends to 24, and v_n times the discount Hessian "
                        + "tends to 16. The endpoint gradient equals zero at X_n and equals "
                        + "C_n delta_n at c_n, where C_n/gamma tends to 8. The discount "
                        + "gradient equals zero at c_n.")),
                    Paragraph(Text(
                        "The mean-value identities also hold when the endpoints coincide. "
                        + "The normalized endpoint Hessian on the segment is eventually nonzero. "
                        + "Solving the endpoint identity gives X_n - c_n as v_n delta_n times "
                        + "a coefficient tending to -1/3. The discount identity then gives the "
                        + "discount gradient at X_n as delta_n times a coefficient tending to -16/3. "
                        + "Stationarity cancels the depth-coordinate Jacobian in the exact curvature "
                        + "formula. The normalized total weight gamma eta_n^3/(gamma v_n^3) tends "
                        + "to 1/2, giving the coefficient limit (1/2)^2 (16/3)^2 / 24. The identity "
                        + "t_n = 4 v_n^2 (1 - v_n^2) gives the scale-normalized limit."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("weighted-anchor-share-finite-ratio-saturation-curvature"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceJointSaturationCurvature"
                    + ".weighted_anchor_share_finite_ratio_saturation_curvature"),
                H("Curvature coefficients for finite positive ratios of tolerance to critical parameter"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix gamma > 0. Take natural-number-indexed legal scales 0 < t_n <= 1 "
                        + "tending to zero, tolerance ratios 0 < eta_n <= 1, and interior shares "
                        + "0 < p_n < 1. Write v_n for the critical parameter and delta_n = "
                        + "1 - eta_n^3 K(v_n) for the signed saturation defect. Suppose eta_n/v_n "
                        + "tends to a finite positive limit lambda and put s = 2^(1/3) lambda. "
                        + "For each index and interior share, let m_n be the value at any minimizer "
                        + "of the original weighted inverse cost with the same three weights and "
                        + "design domain as the preceding theorem.")),
                    Paragraph(Text(
                        "There exists a real sequence A_n tending to "
                        + "(2/3) s^3 (s+1)^2/(1+s+s^2)^2 such that "
                        + "-m_n''(p_n) = gamma v_n^7 delta_n^2 A_n eventually. "
                        + "The share derivative keeps eta_n and t_n fixed. The formula allows "
                        + "either sign of the defect and includes exact ties.")),
                    Paragraph(Text(
                        "The actual minimizing inner ratio X_n satisfies X_n/v_n tending to s. "
                        + "The endpoint Hessian multiplied by X_n/gamma tends to 24, since the "
                        + "normalized reciprocal second derivative tends to 6 and the total "
                        + "anchor and inner weight divided by gamma X_n^3 tends to 1/2. Thus the "
                        + "Hessian multiplied by v_n/gamma tends to 24/s. The exact discount "
                        + "slope tends to 8(1 - 1/s^2), and the defect tends to 1 - s^3.")),
                    Paragraph(Text(
                        "For s distinct from one, the defect is eventually nonzero. Substitute "
                        + "these limits into the exact curvature identity, using "
                        + "1 - s^3 = (1 - s)(1+s+s^2) to simplify the coefficient. At s = 1 the "
                        + "preceding theorem supplies the exact factorization and coefficient 8/27. "
                        + "Limits of eta_n/v_n equal to zero or infinity are outside this statement."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("weighted-anchor-share-extreme-ratio-saturation-curvature"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceJointSaturationCurvature"
                    + ".weighted_anchor_share_extreme_ratio_saturation_curvature"),
                H("Curvature when the tolerance ratio and critical parameter have different scales"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix gamma > 0 and legal sequences of scales t_n and tolerance ratios "
                        + "eta_n with t_n and eta_n tending to zero. Take arbitrary interior "
                        + "shares p_n. For every index and interior share, let m_n be the value "
                        + "at any minimizer of the same original weighted inverse cost as above. "
                        + "The derivative is in the share at fixed t_n and eta_n. Write v_n "
                        + "for the critical parameter.")),
                    Paragraph(Text(
                        "If eta_n/v_n tends to zero, -m_n''(p_n)/(gamma eta_n^3 v_n^4) "
                        + "tends to 4/3. If v_n/eta_n tends to zero, "
                        + "-m_n''(p_n)/(gamma eta_n^7) tends to (8/3) 2^(1/3). "
                        + "The second limit uses the separate condition eta_n tending to zero.")),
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
