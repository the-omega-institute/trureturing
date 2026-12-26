using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.RunLength;

internal sealed class DestutterAdjacentCountDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A compressed word has one letter for each constant run.",
        H("Adjacent changes and destuttered length"),
        Blocks(
            Describe.Lean(DescribeId.Create("destutter-adjacent-count"),
                DeclarationHandle.Create("D5/S1/Words/RunLength/DestutterAdjacentCount."
                    + "length_destutter_eq_countP_adjacent_ne"),
                H("Count the changes between neighboring letters"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("For a finite word over a type with decidable equality, zip the word with "
                        + "its tail and count the pairs with unequal letters. The destuttered word has that "
                        + "many letters, plus one if the original word is nonempty.")),
                    Paragraph(Text("An equal adjacent pair adds no letter. An unequal adjacent pair starts "
                        + "another run. The empty word has no initial letter, and a one-letter word has no "
                        + "adjacent pair."))),
                DescribeRole.Theorem))));
}
