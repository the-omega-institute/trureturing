using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.ProbabilityTransport;

internal sealed class WindowAdaptiveBudgetDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Geometry/ProbabilityTransport/WindowAdaptiveBudget.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed adaptive budget of one reading per cell identifies the joint law and common offset.",
        H("Adaptive recovery within separated activation intervals"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("exists-scan-identifies"),
                DeclarationHandle.Create(Prefix + "exists_scan_identifies"),
                H("One exact reading per cell in the adaptive schedule"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Order a nonempty finite family of positive rates from largest to smallest. "
                            + "The activation time of a rate is log two divided by that rate. Let the "
                            + "offset range from minus a positive radius to the radius. For every pair of "
                            + "cell indices in order, the later activation time exceeds the earlier "
                            + "one by at least four radii. "
                            + "The two possible commands at a level are its activation time plus "
                            + "two and three radii, respectively.")),
                    Paragraph(Text(
                        "Use the first command at successive levels until a reading is positive. "
                            + "The table is nonnegative and each currently active rate has a positive "
                            + "coefficient. The first positive reading therefore locates the first "
                            + "positive cell. When that cell is before the final one, use the second "
                            + "command at its level. The two means there depend only on that cell and "
                            + "the offset. Expanding the hyperbolic sine, the two resulting equations "
                            + "separate the positive and negative exponentials and determine the "
                            + "offset. One command per remaining level before the final cell then "
                            + "determines the masses by forward substitution. The mass sum determines "
                            + "the final cell.")),
                    Paragraph(Text(
                        "When the first positive cell is the last one, its mass is one. The mean at "
                            + "its first command is strictly increasing in the offset, which gives "
                            + "identification without an extra command. In both cases the transcript "
                            + "has one entry per cell. Equal transcripts select the same commands, "
                            + "including the command immediately after the first positive reading.")),
                    Paragraph(Text(
                        "Together with AdaptiveOffsetBudget.adaptive_transcript_collision, this "
                            + "gives the exact deterministic budget. The upper bound applies on the "
                            + "closed simplex, and the lower bound already applies locally at every "
                            + "strictly positive table. The formula is continuous at activation, "
                            + "which supplies the continuity premise of that lower bound."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exists-three-clock-scan"),
                DeclarationHandle.Create(Prefix + "exists_three_clock_scan"),
                H("Sixty-four commands within the three-clock first-prime window"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text(
                        "Use the original 64 three-clock rates and offset bound. Sort the rates for "
                            + "the adaptive commands and permute the table accordingly, which preserves "
                            + "all clipped hyperbolic-sine means. The activation gaps exceed four radii. "
                            + "The rates are at most one, so every activation is at or above log two. "
                            + "They are at least thirty-seven fiftieths, so every activation is at most "
                            + "ninety-four hundredths. Each effective command lies after its activation "
                            + "and at most four radii beyond it, hence strictly between log two and "
                            + "log three for every admissible offset.")),
                    Paragraph(Text(
                        "The 64 exact calibrated model means identify both unknowns, including tables "
                            + "with empty cells and offsets at the endpoints. The exact lower bound "
                            + "applies to arbitrary deterministic policies with the same budget "
                            + "interpretation. Error sensitivity of a decision at a zero reading and "
                            + "finite-trial estimation require different guarantees."))),
                DescribeRole.Theorem))));
}
