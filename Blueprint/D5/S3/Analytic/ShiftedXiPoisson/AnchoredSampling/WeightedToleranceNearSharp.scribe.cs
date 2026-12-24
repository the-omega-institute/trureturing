using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedToleranceNearSharpDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sequences approaching the sharp weighted anchor-share gain",
        H("When the normalized gain approaches eight"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-anchor-share-gain-tendsto-eight-iff"),
                DeclarationHandle.Create(
                    "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceNearSharp"
                    + ".weighted_anchor_share_gain_tendsto_eight_iff"),
                H("The two vanishing rates characterize near equality"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "At each index n, take qₙ, γₙ > 0, 0 < tₙ ≤ 1 and "
                        + "0 ≤ p₁ₙ < p₂ₙ ≤ 1. Let mᵢₙ be the original weighted inverse cost "
                        + "at any global minimizer on 0 < x < y ≤ 1 with tolerances "
                        + "(qₙpᵢₙ, qₙ(1 − pᵢₙ), γₙ) and scale tₙ. Put ηₙ = (qₙ/γₙ)^(1/3). "
                        + "Then (m₁ₙ − m₂ₙ)/(qₙ(p₂ₙ − p₁ₙ)) converges to 8 if and only if "
                        + "ηₙ and tₙ/ηₙ both converge to zero.")),
                    Paragraph(Text(
                        "At a legal design (x, y), the normalized same-design cost difference "
                        + "is the endpoint discount at s = ty and r = x/y divided by y³. "
                        + "Optimality bounds the normalized minimum difference from below by "
                        + "the same-design difference at the lower share's minimizer and "
                        + "from above by the difference at the higher share's minimizer.")),
                    Paragraph(Text(
                        "If the normalized gain converges to 8, so does the endpoint discount "
                        + "at the lower share's minimizer. On any range ε ≤ s ≤ 1 with ε > 0, "
                        + "a discount at most 9 forces ε/6 ≤ r ≤ 2/3. The strict endpoint "
                        + "bound and continuity give a positive margin above 8 on this compact "
                        + "rectangle. Thus s tends to zero. The nonnegative terms of the "
                        + "discount excess above (8 − 2s) times the outer factor then force "
                        + "r and s/r to tend to zero.")),
                    Paragraph(Text(
                        "The rescaled minimizing cost is at least 2q/r² once r ≤ 1/8. "
                        + "The fixed legal trial (1/2, 1) bounds the original minimum by "
                        + "16γ + 64q. Rescaling multiplies both sides by y³ ≤ 1, "
                        + "which keeps 16γ + 64q as an upper bound. The two estimates "
                        + "imply q/γ ≤ 16r². Hence η tends "
                        + "to zero.")),
                    Paragraph(Text(
                        "For small η the optimizer expansion gives y = 1. When η and t "
                        + "tend to zero, dividing the inner-depth expansion by η gives "
                        + "x/η → 2^(1/3) for either share. At the lower share, t/η is the "
                        + "product of s/r and x/η once y = 1, so it tends to zero. "
                        + "Conversely, if η and t/η tend to zero, at the higher share "
                        + "both x and t/x tend to zero. Its endpoint discount converges "
                        + "to 8, which gives the matching upper limit for the gain."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceSharpGain")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceCrossover")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedToleranceExpansion")),
            DocumentEdge.Dependency.Create(GidRef.Create(
                "D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter"))
        ]));
}
