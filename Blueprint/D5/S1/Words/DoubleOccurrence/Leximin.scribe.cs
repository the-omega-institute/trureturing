using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.DoubleOccurrence;

internal sealed class LeximinDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/DoubleOccurrence/Leximin.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "First-occurrence labels give the canonical representatives of the contraction data.",
        H("First-Occurrence Labels"),
        Blocks(
            Describe.Lean(DescribeId.Create("lexicographically-least-labels"),
                DeclarationHandle.Create(Prefix + "Leximin"), H("Lexicographically least labels"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/PermutationPatterns/cohenriderriehlwanghu2026patternrecurrence")),
                Blocks(Paragraph(Text("Give the first distinct letter label 1 and each new letter the next positive label. At its first occurrence, any other permissible label is larger. Hence these lists are the lexicographically least representatives of the classes under relabeling."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("uniqueness-of-the-maximal-expansion"),
                DeclarationHandle.Create(Prefix + "word_injective_of_maximal"), H("Uniqueness of the maximal expansion"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Equal expanded words give equal maximal templates, with the same pairing, lengths and orientations."))), DescribeRole.Theorem))));
}
