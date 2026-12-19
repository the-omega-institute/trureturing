using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.ExpandedChain;

internal sealed class SuppressedCoreDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/ExpandedChain/SuppressedCore.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Pair the two oriented strands using fixed-point-free reversal. Each pair is an individual core edge, so parallel edges and both loop orientations are retained.",
        H("Unoriented suppressed edges"),
        Blocks(
            Describe.Lean(DescribeId.Create("orient"),
                DeclarationHandle.Create(Prefix + "orient"), H("Paired orientation coordinates"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("An edge together with one of two orientations bijects with an oriented strand."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("orient-zero"),
                DeclarationHandle.Create(Prefix + "orient_zero"), H("Representative orientation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Orientation zero is the chosen representative."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("orient-one"),
                DeclarationHandle.Create(Prefix + "orient_one"), H("Opposite orientation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Orientation one reverses the representative."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("orient-reverse"),
                DeclarationHandle.Create(Prefix + "orient_reverse"), H("Orientation reversal"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Reversing an oriented edge switches zero and one."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("edge-length-pos"),
                DeclarationHandle.Create(Prefix + "edgeLength_pos"), H("Positive edge length"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every unoriented strand length is positive."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("length-eq-edge-length"),
                DeclarationHandle.Create(Prefix + "length_eq_edgeLength"), H("Length transport"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The length of an oriented strand equals the length of its underlying core edge."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("tail-reverse"),
                DeclarationHandle.Create(Prefix + "tail_reverse"), H("Reversed tail"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The original head is the reversed tail."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("head-reverse"),
                DeclarationHandle.Create(Prefix + "head_reverse"), H("Reversed head"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The original tail is the reversed head."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("edge-label-apply"),
                DeclarationHandle.Create(Prefix + "edgeLabel_apply"), H("Expanded label application"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The expanded label is the actual dart at the given strand position."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("card-outgoing"),
                DeclarationHandle.Create(Prefix + "card_outgoing"), H("Incidence counts"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The number of oriented strands starting at a branch equals that vertex's degree in the original graph."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("sum-edge-length"),
                DeclarationHandle.Create(Prefix + "sum_edgeLength"), H("Edge count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The sum of core edge lengths equals the number of original graph edges."))), DescribeRole.Theorem))));
}
