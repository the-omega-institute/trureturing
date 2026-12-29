using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.RotationAvoidance;

internal sealed class ArcherBinaryPositionGrammarDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryPositionGrammar.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/archer2024pattern");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Endpoint bits and internal runs characterize the positional length-three words and the length-four exceptions.",
        H("Positional Binary Run Grammars"),
        Blocks(
            Paragraph(Text("The bits are read in label order. An internal run is a maximal constant block with a bit on each side. "
                + "When all internal runs have length one, the word alternates between its first and last constant blocks.")),
            Node("three", "Positional grammar for the length-three cutoff", "position_three_grammar_iff",
                "A nonempty bit word has the positional grammar exactly when it starts and ends with zero, "
                + "some one precedes a zero, and every internal run has length one. Its form is a nonempty initial "
                + "zero block, at least one copy of 10, and any number of further zeros."),
            Node("four-exception", "Grammar of the length-four exceptions", "length_four_exception_grammar_iff",
                "A nonempty bit word has the exception grammar exactly when it starts with zero, ends with one, "
                + "and every internal run has length one. Its form is a nonempty zero block, zero or more copies "
                + "of 10, and a nonempty one block.")
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose) =>
        Describe.Lean(DescribeId.Create("archer-binary-position-" + id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
