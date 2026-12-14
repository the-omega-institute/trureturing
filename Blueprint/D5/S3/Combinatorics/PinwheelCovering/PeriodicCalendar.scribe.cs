using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PinwheelCovering;

internal sealed class PeriodicCalendarDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/PinwheelCovering/PeriodicCalendar.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Periodic Calendars with Equally Spaced Free Slots.",
        H("Periodic Calendars with Equally Spaced Free Slots"),
        Blocks(
            Describe.Lean(DescribeId.Create("cover-residue-word"), DeclarationHandle.Create(Prefix + "cover_residue_word"),
                H("Lifting a Checked Cycle"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The free slots of a finite cyclic word form one residue class modulo a divisor of its length. A bound on the assigned periods makes the repeated-agent gap check finite. Dividing residual periods by the spacing of free slots and rounding up gives the residual scheduling problem."))),
                DescribeRole.Theorem))));
}
