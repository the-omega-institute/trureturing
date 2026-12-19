using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Weil.ZetaTail;

internal sealed class TailAnchorDistortionDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Weil/ZetaTail/TailAnchorDistortion";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The strict positive-ordinate tail has a two-sided bound for absolute distortion to one mark.",
        H("Absolute readout distortion for one tail anchor"),
        Blocks(
            Describe.Lean(DescribeId.Create("strict-tail-anchor-bounds"),
                DeclarationHandle.Create(Gid + ".referenceLaw_tail_anchor_bounds"),
                H("One-anchor bounds for the corrected reference measure"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Fix a real exponent s > 2 and a set S containing almost every ordinate "
                        + "for the corrected reference measure. Use the readout F(u) = u/(log u)ˢ "
                        + "on the strict tail (H,∞). Write W for its integral on that tail "
                        + "and E for 5(log H)^(1−s)/(π firstLiMass). For all sufficiently large "
                        + "H, every real mark r has integral of |F(u) − r| on the tail at least "
                        + "W − E. Some ordinate v in S ∩ (H,4H] gives mark F(v) and an integral "
                        + "at most W + E.")),
                    Paragraph(Text(
                        "The strict mass expansion bounds the mass above 4H by half the mass "
                        + "above H. The readout is increasing there, so the part at or below "
                        + "F(4H) has at least half the tail mass. For marks above this threshold, "
                        + "the additional absolute deviation on that part offsets any reduction "
                        + "of the excess above the threshold. For marks at or below the threshold, "
                        + "the absolute deviation dominates that excess pointwise. Subtracting "
                        + "the threshold times the tail mass from W then gives the lower bound.")),
                    Paragraph(Text(
                        "Positive mass in (H,4H] supplies an allowed ordinate v. Its nonnegative "
                        + "readout is bounded by F(4H), so the triangle inequality bounds "
                        + "its cost by W plus F(4H) times the tail mass. The same mass expansion "
                        + "bounds that product by E. These integrals use the original measure "
                        + "restricted to (H,∞), without normalizing the tail."))),
                DescribeRole.Theorem))));
}
