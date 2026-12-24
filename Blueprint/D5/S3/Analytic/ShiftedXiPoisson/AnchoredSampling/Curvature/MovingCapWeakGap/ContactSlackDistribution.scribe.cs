using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap;

internal sealed class ContactSlackDistributionDocument : IScribeDocumentDefinition
{
    private const string Moving =
        "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Conditional distribution of scaled slack across moving-cap contact",
        H("The slack distribution"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("moving-cap-slack-distribution"),
                DeclarationHandle.Create(Moving + "ContactSlackDistribution.moving_cap_slack_distribution"),
                H("Uniform comparison on measurable slack events"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                          "Fix a radial root ρ and use cap ρ/(1−tW) with weights (1,0,t⁵). "
                        + "The contact point for (t,W) is (0,k), where k=(3B/(2A))^(1/5), A is "
                        + "the anchor scale coefficient and B is the leading gap coefficient. "
                        + "Use Lebesgue measure on the original depths 0<u<v≤1 and arc length of "
                        + "total mass 2π for the unit directions.")),
                    Paragraph(Text(
                          "For every tolerance η>0 there is β>0. For all (t,W) sufficiently "
                        + "close to (0,k) with t>0, choose one sample attaining the infimum Q. "
                        + "Write s=q⋆−r⋆ and let μ denote the q component of the reduced gradient "
                        + "there. Then s≥0, μ≥0 and μs=0.")),
                    Paragraph(Text(
                          "For each 0<ε<β, restrict the sample measure to H<Q+εt². Set "
                        + "a=5AD/(5A+D) with radial coefficient D, w=√(ε/a), λ=μw/ε "
                        + "and σ=s/w. The actual law observes the centered slack (q−r−s)/w. "
                        + "The reference law has density proportional to the positive part of "
                        + "1−v²−λv on v>−σ. The actual and reference masses are finite and "
                        + "positive. After normalization, the difference of the probabilities "
                        + "of any Borel event is at most η.")),
                    Paragraph(Text(
                          "Intersect both comparison sublevels with the inverse image of "
                        + "the same event. This leaves their angular sections even, so the "
                        + "same angular Jacobian bounds apply. The model density follows from "
                        + "the elliptical slices on every right half-line. The lower and upper "
                        + "measures control both laws. Contraction toward the minimizer makes "
                        + "their total masses relatively close before normalization."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactSublevelVolume")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactJointDirection")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactCurve")),
            DocumentEdge.Dependency.Create(GidRef.Create(Moving + "ContactProfile"))
        ]));
}
