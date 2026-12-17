using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedToleranceSaturationCurvatureRateDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Quadratic vanishing of the attained share curvature",
        H("The exact rate at a fixed sampling scale"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-anchor-share-saturation-curvature-rate"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceSaturationCurvatureRate"
                    + ".weighted_anchor_share_saturation_curvature_rate"),
                H("The squared phase defect gives a strictly positive limiting coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix an outer weight gamma > 0, a scale 0 < t <= 1, and a share p in (0, 1). "
                        + "For every legal tolerance eta and every interior share r, select an actual "
                        + "minimizer of the original weighted inverse cost with weights "
                        + "(q(eta)r, q(eta)(1 - r), gamma), where q(eta) = gamma eta^3. "
                        + "Let m_eta(r) be its value and a(eta) its inner depth at share p. "
                        + "The attainment theorem supplies such selections.")),
                    Paragraph(Text(
                        "Put v = criticalParameter(t), x_c = critical(t), K = threshold(v), "
                        + "eta_0 = K^(-1/3), and delta(eta) = 1 - eta^3 K. The tie eta_0 "
                        + "lies in (0, 1). Its minimizing depth is a_c = 1 - sqrt(1 - t x_c), "
                        + "strictly between zero and the outer depth 1 - sqrt(1 - t). "
                        + "Write H_0 for the second depth derivative of the transformed slice "
                        + "at (eta_0, a_c), D(a) = discount(t, a(2 - a)/t), and "
                        + "C = (2(1 - a_c)/t)(8 - 2t)gamma(1 - v^2)/(1 - x_c)^2.")),
                    Paragraph(Text(
                        "The depth gradient at a_c is C delta(eta). At each fixed depth the "
                        + "gradient and Hessian are affine in q(eta). Bracketing the unique "
                        + "stationary depth between nearby points where the tie gradient has "
                        + "opposite signs gives a(eta) tending to a_c. The slope of the tie "
                        + "gradient tends to H_0, so (a(eta) - a_c)/delta(eta) tends to -C/H_0. "
                        + "The discount has D'(a_c) = 0 and D''(a_c) > 0.")),
                    Paragraph(Text(
                        "The exact share curvature formula therefore gives the strictly positive "
                        + "limit q(eta_0)^2 (C D''(a_c))^2 / H_0^3 for "
                        + "-m_eta''(p)/delta(eta)^2. Both limits take eta to eta_0 from both sides "
                        + "through 0 < eta <= 1, with the tie itself excluded. They hold at each "
                        + "fixed scale and interior share, including t = 1, for every such selection."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceCrossover")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceSaturation")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceShareCurvature"))
        ]));
}
