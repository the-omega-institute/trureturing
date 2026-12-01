using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Midline;

internal sealed class CayleyDepthMomentGapDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Midline/CayleyDepthMomentGap";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Two cosine moments distinguish one and two applications of a conjugate-symmetric short-arc preparation.",
        H("Distinguishing phase depths with a common reference"),
        Blocks(
            Describe.Lean(DescribeId.Create("positive-mean-depth-gaps"),
                DeclarationHandle.Create($"{Module}.mean_depth_gaps_pos"),
                H("Strict order of the first, second, and fourth mean cosines"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Let the positive input angle lie strictly between zero and one third of pi. "
                    + "For a probability measure with integrable first, second, and fourth cosine harmonics, "
                    + "their means are strictly decreasing. Both successive gaps follow from the double-angle "
                    + "identity and positivity of the integral of a strictly positive integrable function."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("common-reference-gap"),
                DeclarationHandle.Create($"{Module}.reference_gap_bound"),
                H("A bound uniform in the phase reference"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("At any phase reference alpha the larger absolute contrast "
                    + "among A cos(alpha) and B cos(2 alpha) is at least half the smaller of A and B, "
                    + "for nonnegative A and B. If the first cosine has absolute value below one half, "
                    + "the double-angle cosine has absolute value at least one half. In the conjugate-pair "
                    + "experiment the two positive mean gaps above give A and B. The reference here is "
                    + "twice the angle of the spinor reference ray."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("attained-common-reference-minimum"),
                DeclarationHandle.Create($"{Module}.reference_gap_minimax"),
                H("The smallest possible contrast and its attaining reference"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For positive gaps A and B, set x to 2B divided by "
                    + "A plus the square root of A squared plus eight times B squared. "
                    + "The maximum of the two absolute contrasts is at least A times x "
                    + "for every phase reference. At arccos(x) the first contrast and "
                    + "the absolute second contrast both equal A times x."))),
                DescribeRole.Theorem)
        )));
}
