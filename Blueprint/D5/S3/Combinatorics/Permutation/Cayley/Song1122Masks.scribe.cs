using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song1122MasksDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song1122Masks";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Counting legal threshold transitions.",
        H("Counting legal threshold transitions"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("insertioncount-repeat"),
                DeclarationHandle.Create(Module + ".insertionCount_repeat"),
                H("Preserving or lowering a first repeat"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("For a reduced word with a repeat, partition the legal position masks by the location of the relocated old repeat. The new repeat either occurs at that position or is the second new maximum at an earlier position."))),
                DescribeRole.Theorem))));
}
