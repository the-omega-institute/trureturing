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
                DescribeId.Create("rankavoidercount-five-three-eq-137-iff"),
                DeclarationHandle.Create(Module + ".rankAvoiderCount_five_three_eq_137_iff"),
                H("A separating coefficient"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley"), LibraryNoteRef.Create("D5/L/PermutationPatterns/cerbai2026pattern")),
                Blocks(
                    Paragraph(Text("At host length five and exact maximum three, the native avoidance count equals 137 precisely for the eight listed patterns. The finite checker enumerates surjective length-four patterns of each possible rank, uses the verified adjacent-length deletion test on surjective hosts, and checks its Boolean assertion by kernel reduction."))),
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
