using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.RotationAvoidance;

internal sealed class ArcherBinaryValueGrammarDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/RotationAvoidance/ArcherBinaryValueGrammar.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/archer2024pattern");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The final bit determines how the two value-side obstructions translate into a binary run form.",
        H("Value-Side Binary Run Grammars"),
        Blocks(
            Node("four-long-run", "Long internal runs with endpoints zero and one", "length_four_value_long_iff",
                "For a nonempty bit word starting at zero and ending at one, at least one of the two value-side "
                + "run obstructions occurs exactly when an internal run has length at least two. The final one "
                + "guarantees a right flank for the low obstruction's zero run. The initial zero guarantees "
                + "a left flank for the high obstruction's one run."),
            Node("three", "Value grammar for the length-three cutoff", "value_three_grammar_iff",
                "A nonempty bit word belongs to the value length-three grammar exactly when its endpoints are zero, "
                + "some one precedes a zero, and both value-side run obstructions are absent. Its form is a nonempty "
                + "zero block, zero or more copies of 10, a nonempty one block, and one terminal zero.")
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose) =>
        Describe.Lean(DescribeId.Create("archer-binary-value-" + id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
