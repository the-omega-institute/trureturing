using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S1.Words.DoubleOccurrence;

internal sealed class StructureDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S1/Words/DoubleOccurrence/Structure.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Repeat and return reductions and the mate involution of a double occurrence word.",
        H("Repeat and Return Reductions"),
        Blocks(
            Describe.Lean(DescribeId.Create("double-occurrence"),
                DeclarationHandle.Create(Prefix + "OccursTwice"), H("Double occurrence"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/PermutationPatterns/cohenriderriehlwanghu2026patternrecurrence")),
                Blocks(Paragraph(Text("Every letter that occurs in the word occurs exactly twice."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("one-reduction"),
                DeclarationHandle.Create(Prefix + "Reduces"), H("One reduction"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/PermutationPatterns/cohenriderriehlwanghu2026patternrecurrence")),
                Blocks(Paragraph(Text("Factor the list as u, first, v, second, z. The first block is nonempty. The second block equals the first block or its reversal. The three surviving lists concatenate in their original order."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("pattern-recurrence-index-exactly-two"),
                DeclarationHandle.Create(Prefix + "IndexTwo"), H("Pattern recurrence index exactly two"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromLiterature(LibraryNoteRef.Create("D5/L/PermutationPatterns/cohenriderriehlwanghu2026patternrecurrence")),
                Blocks(Paragraph(Text("A two-step sequence reaches the empty word, and a one-step sequence cannot. Two steps also imply the initial word is nonempty, which excludes index zero."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("a-reduction-to-the-empty-word"),
                DeclarationHandle.Create(Prefix + "reduces_nil_iff"), H("A reduction to the empty word"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("A list reduces to empty in one step exactly when it is an entire repeat or return."))), DescribeRole.Theorem))));
}
