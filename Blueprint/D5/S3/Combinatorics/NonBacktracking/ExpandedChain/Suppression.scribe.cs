using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.NonBacktracking.ExpandedChain;

internal sealed class SuppressionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/NonBacktracking/ExpandedChain/Suppression.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/lisunyang2026extremal");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In a finite connected simple graph of minimum degree at least two, a branch is a vertex of degree at least three.",
        H("Degree-two continuation"),
        Blocks(
            Describe.Lean(DescribeId.Create("continuation"),
                DeclarationHandle.Create(Prefix + "continuation"), H("The partial continuation bijection"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Arrival at a degree-two head determines its unique nonreversing departure. Reversing before and after continuation yields its inverse."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("step-reverse"),
                DeclarationHandle.Create(Prefix + "reverse"), H("Reversal of a continuation step"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Reversing the two darts of a legal degree-two step produces the reverse step."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("advance-step"),
                DeclarationHandle.Create(Prefix + "advance_step"), H("Advance performs a continuation"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At a degree-two head, advance satisfies the defining Step relation."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("step-advance-eq"),
                DeclarationHandle.Create(Prefix + "advance_eq"), H("Uniqueness of advance"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every Step from a given dart has the same next dart as advance."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("advance-hits-branch"),
                DeclarationHandle.Create(Prefix + "advance_hits_branch"), H("Every dart reaches a branch"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Given connectedness, minimum degree at least two and an existing branch, the finite set of trapped darts would be closed under continuation and force a trapped branch, a contradiction."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("branch-card-bounds"),
                DeclarationHandle.Create(Prefix + "branch_card_bounds"), H("Degree excess bounds the branch count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If the edge count exceeds the vertex count, the number of branches is positive and at most twice the edge surplus."))), DescribeRole.Theorem))));
}
