using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedToleranceUniformRatioCurvatureDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Uniform small-scale curvature of the attained weighted inverse cost",
        H("A single relative error bound for all positive tolerance ratios"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-anchor-share-uniform-ratio-saturation-curvature"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceUniformRatioCurvature"
                    + ".weighted_anchor_share_uniform_ratio_saturation_curvature"),
                H("Uniform relative error for the attained share curvature"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix gamma > 0, legal scale 0 < t <= 1 and tolerance ratio 0 < eta <= 1. "
                        + "For each interior r, choose any minimizer of the weighted inverse cost over "
                        + "0 < x < y <= 1 with weights (gamma eta^3 r, gamma eta^3 (1-r), gamma). "
                        + "Let m(r) be its attained value. Differentiate in the share at fixed t and eta.")),
                    Paragraph(Text(
                        "Write v = sqrt((1 - sqrt(1 - t))/2), delta = 1 - eta^3 K(v), "
                        + "and s = 2^(1/3) eta/v, where K is the threshold function in WeightedToleranceCrossover. "
                        + "If v + eta <= 1/1024, at each interior share p "
                        + "the negative curvature equals gamma v^7 delta^2 "
                        + "times 2s^3(s+1)^2/[3(1+s+s^2)^2] times (1+R), "
                        + "where |R| <= 640(v+eta). The same equality gives zero at an exact tie.")),
                    Paragraph(Text(
                        "At the actual minimizing ratio X, clearing the reciprocal factors in the "
                        + "endpoint gradient gives eta^3 = f(X), with f(x) = x^3 A(x), where A "
                        + "and its derivative stay bounded on [0,1/4]. At c = v/(1+v) the gradient "
                        + "formula gives K(v) f(c) = 1. A Cauchy mean value argument compares "
                        + "f(X)-f(c) to X^3-c^3 with a positive multiplier near 1/2. "
                        + "The discount slope contains the exact factor X-c. The quotient for the "
                        + "attained curvature then contains delta^2 even when X=c.")),
                    Paragraph(Text(
                        "Normalizing X by 2^(1/3) eta and c by v bounds the relative errors in "
                        + "the linear and quadratic expressions for all positive ratios. "
                        + "The logarithm of the positive product of curvature factors is bounded "
                        + "in absolute value by 320(v+eta). The scalar logarithm estimate gives "
                        + "the stated bound on R."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceJointSaturationCurvature"))
        ]));
}
