using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class BoundedDensityDifferenceDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Geometry/ProbabilityTransport/BoundedDensityDifference";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Which signed profiles are differences of two bounded probability densities.",
        H("Differences of densities with common bounds"),
        Blocks(
            Describe.Lean(DescribeId.Create("bounded-density-difference"),
                DeclarationHandle.Create(Gid + ".exists_bounded_density_difference_iff"),
                H("Joint normalization in a common density interval"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Let P be a probability measure, h measurable, and lo and upp real. "
                        + "Two measurable functions in [lo, upp] almost everywhere "
                        + "can each integrate to one and differ by h exactly when h has mean zero, "
                        + "|h| ≤ upp − lo almost everywhere, and ∫ max(h, 0) dP ≤ min(1 − lo, upp − 1). "
                        + "The bounds imply integrability. For lo ≥ 0 the functions are probability densities.")),
                    Paragraph(Text(
                        "The positive part of h fits below each of the excesses p − lo and upp − q. "
                        + "Conversely write m for its integral. Zero total difference gives equal "
                        + "positive and negative masses. The common part can vary pointwise between "
                        + "lo and upp − |h|. A constant fraction of the available interval provides "
                        + "exactly the integrated mass 1 − m. When the interval has zero integrated "
                        + "width, the two mass inequalities force the required additional mass to zero."))),
                DescribeRole.Theorem))));
}
