using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedToleranceSharpGainDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The sharp cost gain of moving weighted tolerance to the anchor",
        H("Sharp uniform anchor-share gain"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-anchor-share-gain-sharp"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceSharpGain"
                    + ".weighted_anchor_share_gain_sharp"),
                H("Eight times the transferred tolerance is a sharp lower bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Take total anchor and inner tolerance q > 0, outer tolerance γ > 0, "
                        + "and scale 0 < t ≤ 1. The original cost with tolerances (qp, q(1−p), γ) "
                        + "attains its minimum at every share p in [0,1]. For p₁ < p₂, the cost "
                        + "at any legal design under p₁ exceeds the attained cost under p₂ "
                        + "by more than 8q(p₂−p₁).")),
                    Paragraph(Text(
                        "With γ = 1, q = η³, t = η² and 0 < η ≤ 1/32, choose shares 0 and 1. "
                        + "Their attained cost difference divided by q lies between 8 and "
                        + "8 + 54η, with strict inequality at the lower endpoint. The gain "
                        + "bound is therefore sharp across all legal scales and tolerances.")),
                    Paragraph(Text(
                        "The physical depth transformation reduces a fixed design to the "
                        + "outer endpoint by rescaling both ratios. A square controls the "
                        + "inner-ratio part of the endpoint discount. Its residual polynomial "
                        + "has positive coefficients in the Bernstein basis on [0,3/4]. "
                        + "The optimizer expansion controls the discount in the joint "
                        + "small-tolerance and small-scale limit."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceCrossover")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceExpansion")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition"))
        ]));
}
