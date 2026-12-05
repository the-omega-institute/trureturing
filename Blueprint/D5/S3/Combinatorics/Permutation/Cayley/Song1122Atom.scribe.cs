using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song1122AtomDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song1122Atom";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The all-distinct contribution.",
        H("The all-distinct contribution"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("all-distinct-count"),
                DeclarationHandle.Create(Module + ".all_distinct_count"),
                H("All-distinct avoiders"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("A surjective word of length n with n distinct letters is a permutation of Fin n. It avoids 1122. Its count is n factorial, including the single empty word."))),
                DescribeRole.Theorem))));
}
