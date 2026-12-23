using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song101LengthFiveDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song101LengthFive";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The full exact-maximum equivalence class of 1112",
        H("The full exact-maximum equivalence class of 1112"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("outside-match-refutation"),
                DeclarationHandle.Create(Module + ".result"),
                H("No outside pattern matches the separating coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley"), LibraryNoteRef.Create("D5/L/PermutationPatterns/cerbai2026pattern")),
                Blocks(
                    Paragraph(Text("The claim posits a length-four Cayley pattern outside the eight listed patterns with native avoidance count 137 at host length five and exact maximum three. The refutation enumerates surjective length-four patterns of each possible rank, applies the verified adjacent-length deletion test on surjective hosts, and checks the Boolean result by kernel reduction.")),
                    Paragraph(Text("The existing rank-three witness gives 137 for 1112 at this index. The graded-class theorem gives the same count for the other listed patterns, so the count is 137 exactly for the eight listed patterns."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("exact-maximum-equivalent-1112-iff"),
                DeclarationHandle.Create(Module + ".exact_maximum_equivalent_1112_iff"),
                H("Classification among length-four Cayley patterns"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley"), LibraryNoteRef.Create("D5/L/PermutationPatterns/cerbai2026pattern")),
                Blocks(
                    Paragraph(Text("Agreement with 1112 for every length and exact maximum implies agreement at the separating coefficient, which forces membership in the eight-pattern class. The converse follows from reversal, complementation and the independent graded recurrences. The earlier equivalence follows from ordinary-word equivalence and binomial inversion as in Song’s Corollary 9.2."))),
                DescribeRole.Theorem))));
}
