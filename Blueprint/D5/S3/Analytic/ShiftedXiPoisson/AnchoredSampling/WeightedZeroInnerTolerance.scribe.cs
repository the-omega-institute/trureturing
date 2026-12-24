using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling;

internal sealed class WeightedZeroInnerToleranceDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted sampling with exact inner readings",
        H("Attained and unattained weighted costs"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("weighted-zero-inner-transition"),
                DeclarationHandle.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedZeroInnerTolerance"
                    + ".weighted_zero_inner_transition"),
                H("Unique design and outer-depth cap at zero inner tolerance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let the anchor and outer tolerances α and γ be positive and set the inner "
                        + "tolerance β to zero. At each scale 0 < t ≤ 1 the original weighted cost "
                        + "has a unique minimizing design (xₜ,vₜ) over 0 < xₜ < vₜ ≤ 1. "
                        + "Its physical outer depth is t vₜ = min(t,v₁), where v₁ is at least "
                        + "one half and equals one exactly when α ≤ γ.")),
                    Paragraph(Text(
                        "In transformed depths 0 < a < b ≤ 1 − √(1 − t), the anchor "
                        + "term bounds the normalized cost below by 3α/(4a) and the outer term "
                        + "bounds it below by 3γ/[4(b − a)]. These bounds give a compact set "
                        + "containing all designs below a fixed reference cost. The outer term "
                        + "is strictly log-convex because the affine coordinates b and b − a "
                        + "jointly determine the design. The transformed minimum therefore obeys "
                        + "the same clipping law as in the positive inner-tolerance case. "
                        + "At scale one half the radial comparison places the optimum at the "
                        + "outer cap, which supplies the lower bound on v₁."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("weighted-anchor-only-no-minimum"),
                DeclarationHandle.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/WeightedZeroInnerTolerance"
                    + ".weighted_anchor_only_no_minimum"),
                H("Nonattainment with only anchor uncertainty"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "If α > 0 and both reading tolerances are zero, no legal design attains "
                        + "the minimum at any scale 0 < t ≤ 1. At fixed sum a + b, moving the "
                        + "transformed depths toward each other increases their product while "
                        + "keeping them strictly ordered and within the cap. The normalized "
                        + "anchor cost strictly decreases along this move."))),
                DescribeRole.Theorem)),
        [
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedOuter")),
            DocumentEdge.Dependency.Create(
                GidRef.Create("D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingWeightedTransition"))
        ]));
}
