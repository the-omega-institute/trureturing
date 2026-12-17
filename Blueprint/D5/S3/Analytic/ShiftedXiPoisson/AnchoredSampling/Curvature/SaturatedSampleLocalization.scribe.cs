using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature;

internal sealed class SaturatedSampleLocalizationDocument : IScribeDocumentDefinition
{
    private const string Curvature =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Locate near-minimizing Hessian samples in the saturated regime",
        H("Scaled depths in the saturated moving-cap regime"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("saturated-near-minimizers-localize"),
                DeclarationHandle.Create(Curvature + "SaturatedSampleLocalization.saturated_near_minimizers_localize"),
                H("Optimal half-gap and radial centering"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let ρ be a root of the anchor radial numerator. Let the cap c(t) "
                        + "tend to ρ as t decreases to zero. Write W(t)=(1−ρ/c(t))/t "
                        + "and k=(3b/(2A))^(1/5), with the threshold coefficients A and b. "
                        + "Assume that for each a<k, eventually a<W(t). Use anchor weight 1 "
                        + "and gap weights t⁵s(t) and t⁵(1−s(t)), where s(t) is eventually in [0,1].")),
                    Paragraph(Text(
                        "A feasible sample p(t) consists of depths 0<u(t)<v(t)≤1 and a Euclidean "
                        + "unit direction d(t). Let H(t,p) be the normalized directional Hessian at "
                        + "sample p and Q(t) its infimum over the same feasible set. Along every "
                        + "eventually feasible path p(t) for which (H(t,p(t))−Q(t))/t² tends to zero, "
                        + "the half-gap (v(t)−u(t))/(2t) tends to k. The free radial depth "
                        + "ρ/c(t) minus the sample mean, divided by t, tends to zero.")),
                    Paragraph(Text(
                        "The saturated value law fixes the scaled sample energy. The local lower "
                        + "bound retains the radial square about the free center. A positive quadratic "
                        + "term and inverse-cube term bound the half-gap and keep it away from zero. "
                        + "The radial square bounds the centered mean error on the same sublevel. "
                        + "The scalar optimizer gap then controls the half-gap, while the radial term "
                        + "forces convergence to the moving center at scale t.")),
                    Paragraph(Text(
                        "The offset may diverge to positive infinity or converge to k from below. "
                        + "The method gives qualitative convergence under the eventual lower-offset "
                        + "condition. Negative unbounded offsets use a different scale."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "SaturatedMovingCapWeakGap")),
            DocumentEdge.Dependency.Create(GidRef.Create(Curvature + "ProfileHalfGap")),
        ]));
}
