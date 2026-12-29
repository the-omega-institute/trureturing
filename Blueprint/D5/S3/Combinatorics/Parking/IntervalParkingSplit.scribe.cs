using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Parking;

internal sealed class IntervalParkingSplitDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The last car gives a recurrence for successful parking under a displacement bound.",
        H("The last-car recurrence"),
        Blocks(
            Describe.Lean(DescribeId.Create("parking-last-car-count"),
                DeclarationHandle.Create(
                    "D5/S3/Combinatorics/Parking/IntervalParkingSplit.actual_last_car"),
                H("Count by the last car's landing spot"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A successful word on n + 1 spaces splits at the last "
                    + "landing, a + 1. The two earlier runs use a and n minus a spaces. "
                    + "Choose which a of the n earlier arrivals come from the left run, and "
                    + "choose the last preference among the earlier positions within the "
                    + "displacement bound of the vacancy. Multiplying these choices and "
                    + "the two smaller counts gives the summand for a."))),
                DescribeRole.Theorem)), []));
}
