using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.DoubleOccurrence;

internal sealed class TemplateDeletionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/DoubleOccurrence/TemplateDeletion.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Deleting a paired block from an expansion realizes the reduced word.",
        H("Deleting a Paired Block"),
        Blocks(
            Describe.Lean(DescribeId.Create("the-mate-map-after-deletion"),
                DeclarationHandle.Create(Prefix + "realizes_deletedWord"), H("The mate map after deletion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Remove both slots of one pair and keep the remaining slots in order. Relabeling their positions gives the mate map of the reduced word."))), DescribeRole.Theorem))));
}
