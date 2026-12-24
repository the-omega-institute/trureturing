using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song101SymmetryDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song101Symmetry";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Reversal and complementation at fixed exact maximum",
        H("Reversal and complementation at fixed exact maximum"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rankavoidercount-reverse"),
                DeclarationHandle.Create(Module + ".rankAvoiderCount_reverse"),
                H("Reverse the host and the pattern"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley"), LibraryNoteRef.Create("D5/L/PermutationPatterns/cerbai2026pattern")),
                Blocks(
                    Paragraph(Text("Reversing each position set and reversing the index of an occurrence gives an increasing occurrence in the reversed host. The host function remains surjective onto the same ranks. The involution induces an equivalence on the two native avoiding fibers."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rankavoidercount-complement"),
                DeclarationHandle.Create(Module + ".rankAvoiderCount_complement"),
                H("Complement the host and the pattern"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley"), LibraryNoteRef.Create("D5/L/PermutationPatterns/cerbai2026pattern")),
                Blocks(
                    Paragraph(Text("Complementing both alphabets reverses all strict comparisons and preserves ties. Both exact alphabets keep their sizes. Complementation is its own inverse and induces an equivalence on the avoiding fibers."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rankavoidercount-triplepatterns"),
                DeclarationHandle.Create(Module + ".rankAvoiderCount_triplePatterns"),
                H("Eight patterns have the same exact-grade counts"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley"), LibraryNoteRef.Create("D5/L/PermutationPatterns/cerbai2026pattern")),
                Blocks(
                    Paragraph(Text("The reversal and complementation orbits of 1112 and 1121 give 1112, 1121, 1211, 2111, 2221, 2212, 2122 and 1222. The independent graded recurrences identify the counts of the two representatives. Song’s Corollary 9.2 gives the earlier implication from known word-equivalence."))),
                DescribeRole.Theorem))));
}
