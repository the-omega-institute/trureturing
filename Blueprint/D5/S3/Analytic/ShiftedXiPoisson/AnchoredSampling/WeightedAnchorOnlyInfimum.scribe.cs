using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedAnchorOnlyInfimumDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The infimum with only anchor uncertainty",
        H("Coalescing sampling depths"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-anchor-only-infimum"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedAnchorOnlyInfimum"
                    + ".weighted_anchor_only_infimum"),
                H("Exact infimum and limiting collision depth"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a scale 0 < t ≤ 1 and anchor tolerance α > 0. With both other "
                        + "tolerances zero, put u = min(3/4, 1 − √(1 − t)). The original cost has "
                        + "infimum t³α(4 − 3u + 2u²)/(2u³(1 − u)) over 0 < x < y ≤ 1. Every "
                        + "legal pair has strictly higher cost. The costs of a legal sequence "
                        + "tend to the infimum exactly when both physical depths tend to "
                        + "min(t,15/16).")),
                    Paragraph(Text(
                        "At each transformed mean depth, the cost excess over its diagonal "
                        + "value controls the squared node separation. A derivative bound on "
                        + "the diagonal cost also controls the squared distance from u. "
                        + "Together the estimates force both depths to converge. The rational "
                        + "anchor-only cost is continuous at the limiting diagonal pair, "
                        + "which gives the converse and a legal approximating sequence."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition"))
        ]));
}
