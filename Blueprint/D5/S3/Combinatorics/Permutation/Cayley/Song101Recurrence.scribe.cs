using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song101RecurrenceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song101Recurrence";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Exact-grade recurrence for the triple-letter patterns",
        H("Exact-grade recurrence for the triple-letter patterns"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("count1112-recurrence"),
                DeclarationHandle.Create(Module + ".count1112_recurrence"),
                H("The 1112 recurrence from the last rank"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley"), LibraryNoteRef.Create("D5/L/PermutationPatterns/cerbai2026pattern")),
                Blocks(
                    Paragraph(Text("If the last position carries the minimum, the rank-zero prefix of the last-position decomposition has empty mask. Its two upper counts are at grades k and k + 1. If the minimum is earlier, there are exactly one or two minimum positions. Three would form an occurrence with the final larger letter.")),
                    Paragraph(Text("Deleting the earlier minimum leaves a smaller 1112 avoider. The inverse restores the minimum on a mask avoiding the last position. Counting the two mask sizes gives the binomial weights and produces the stated recurrence at output length n + 2 and grade k + 1."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("native-exact-maximum-1112-eq-1121"),
                DeclarationHandle.Create(Module + ".native_exact_maximum_1112_eq_1121"),
                H("Agreement at every length and exact maximum"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley"), LibraryNoteRef.Create("D5/L/PermutationPatterns/cerbai2026pattern")),
                Blocks(
                    Paragraph(Text("The independent recurrences agree. Lengths zero and one have matching underlying words because no length-four occurrence fits, and positive length at grade zero is empty. Strong induction gives equality of the counts at every pair. The native count is the cardinal of the surjective words passing the scattered avoidance test.")),
                    Paragraph(Text("Song’s Corollary 9.2 already yields this equality from ordinary-word equivalence and binomial inversion. The proof here compares the two graded decompositions."))),
                DescribeRole.Theorem))));
}
