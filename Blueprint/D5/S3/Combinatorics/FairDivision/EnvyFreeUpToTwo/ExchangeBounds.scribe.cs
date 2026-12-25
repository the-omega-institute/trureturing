using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.FairDivision.EnvyFreeUpToTwo;

internal sealed class ExchangeBoundsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/FairDivision/EnvyFreeUpToTwo/ExchangeBounds";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/SetFamilies/ashurietal2024ef2x");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exchanges between supported bundles.",
        H("Exchanges between supported bundles"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("ef2x-exchangebounds"),
                DeclarationHandle.Create(Module + ".high_support_oriented"),
                H("Exchanges between supported bundles"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Assume no complete EF2X allocation exists and that each agent has positive item values and distinct values for distinct bundles. Start at the extremal bound with an ordered StageStar configuration in which the third bundle's one-deletion value exceeds the first bundle's full value for the third bundle's supporter. Keeping the first two bundles, one can choose the last two bundles and their supporters to preserve these conditions. Both supporters then prefer the two-deletion value of the fourth bundle to those of the first two full bundles, and weakly prefer it to the two-deletion value of the third bundle."))),
                DescribeRole.Theorem))));
}
