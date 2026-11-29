using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Analytic.GoldenTomography;

internal sealed class PairedClockPoleCountDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Opposite exterior clock differences can hide active pole count even with a fixed first moment.",
        H("Paired clock observations"),
        Blocks(Describe.Lean(
            DescribeId.Create("paired-clock-pole-count-obstruction"),
            DeclarationHandle.Create("D5/S3/Analytic/GoldenTomography/PairedClockPoleCount."
                + "paired_clock_pole_count_obstruction"),
            H("The paired differences do not identify active pole count"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(
                "The two-pole model and its reflection average agree on the mass at each squared pole. "
                + "Their total residue is one sixteenth and both first moments vanish. "
                + "The complementary sum at frequency one separates their responses."))),
            DescribeRole.Theorem))));
}
