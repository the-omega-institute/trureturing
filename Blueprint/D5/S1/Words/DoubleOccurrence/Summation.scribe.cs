using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.DoubleOccurrence;

internal sealed class SummationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/DoubleOccurrence/Summation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Grouping by pair count and long-pair count gives the size enumeration.",
        H("Summing the Length Allocations"),
        Blocks(
            Describe.Lean(DescribeId.Create("the-grouped-count"),
                DeclarationHandle.Create(Prefix + "sizeWord_card"), H("The grouped count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Sum the accepted template counts multiplied by their allocation counts, grouping by number of pairs and number of long pairs."))), DescribeRole.Theorem))));
}
