using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.ExpandedChain;

internal sealed class StrandsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Strands.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A strand starts with a dart leaving a branch and ends at the first subsequent branch head. Its length counts the darts, including the terminal dart.",
        H("Oriented strands"),
        Blocks(
            Describe.Lean(DescribeId.Create("at-index-zero"),
                DeclarationHandle.Create(Prefix + "atIndex_zero"), H("Initial dart"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The zeroth position is the original dart."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("terminal-head"),
                DeclarationHandle.Create(Prefix + "terminal_head"), H("Terminal head"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The first terminal position has branch head."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("step-at-index"),
                DeclarationHandle.Create(Prefix + "step_atIndex"), H("Internal continuation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Each step before the terminal position is a legal degree-two continuation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("internal-tail"),
                DeclarationHandle.Create(Prefix + "internal_tail"), H("Internal degree"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A positive position through the terminal position has degree-two tail."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reverse-segment"),
                DeclarationHandle.Create(Prefix + "reverse_segment"), H("Reversed positions"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Reversing a segment and advancing k times reaches the reverse of the original dart at the reflected position."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("length-pos"),
                DeclarationHandle.Create(Prefix + "length_pos"), H("Positive strand length"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every strand contains its first dart."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("terminal-reverse"),
                DeclarationHandle.Create(Prefix + "terminal_reverse"), H("Reversed terminal index"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Reversal preserves the terminal index."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("length-reverse"),
                DeclarationHandle.Create(Prefix + "length_reverse"), H("Reversed length"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The two orientations of a strand have the same length."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reverse-involutive"),
                DeclarationHandle.Create(Prefix + "reverse_involutive"), H("Involution of oriented strands"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Reversal twice returns the starting dart of the strand."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("reverse-ne"),
                DeclarationHandle.Create(Prefix + "reverse_ne"), H("Fixed-point-free reversal"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A strand cannot equal its reverse, including a strand that returns to its own branch."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("label"),
                DeclarationHandle.Create(Prefix + "label"), H("Dart coordinates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The disjoint union of strand positions is equivalent to all actual graph darts."))), DescribeRole.Definition))));
}
