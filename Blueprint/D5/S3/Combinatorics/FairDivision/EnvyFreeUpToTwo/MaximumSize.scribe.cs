using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo;

internal sealed class MaximumSizeDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/MaximumSize";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FairDivision/ashurietal2024ef2x");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Largest supported bundle.",
        H("Largest supported bundle"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ef2x-maximumsize"),
                DeclarationHandle.Create(Module + ".low_support_common"),
                H("Largest supported bundle"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Among the remaining complete configurations, maximize the number of goods in the third bundle. Moving the cheapest good out of the fourth bundle forces a strict comparison in the holder's one-deletion value."))),
                DescribeRole.Theorem))));
}
