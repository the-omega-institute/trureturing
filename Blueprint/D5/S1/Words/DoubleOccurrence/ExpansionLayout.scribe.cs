using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.DoubleOccurrence;

internal sealed class ExpansionLayoutDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/DoubleOccurrence/ExpansionLayout.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Block lengths and orientations reconstruct the original positional mate involution.",
        H("Recovering Expansion Data"),
        Blocks(
            Describe.Lean(DescribeId.Create("recovery-of-the-reversal-flag"),
                DeclarationHandle.Create(Prefix + "recover_reversed"), H("Recovery of the reversal flag"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A maximal expansion recovers the orientation of each pair from its realized mate map. Singletons have one orientation."))), DescribeRole.Theorem))));
}
