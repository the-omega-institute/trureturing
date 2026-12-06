using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song1212RunsDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song1212Runs";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Run starts and the binomial transform",
        H("Run starts and the binomial transform"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("runsequiv"),
                DeclarationHandle.Create(Module + ".runsEquiv"),
                H("runsEquiv"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("On a chain with one initial position and n subsequent positions, retain the first position of each run. The resulting letters give a primitive avoider on the run starts. Expand each letter over the positive interval up to the next start, keeping exact support."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("binomial-transform"),
                DeclarationHandle.Create(Module + ".binomial_transform"),
                H("binomial transform"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("For n at least zero, the number of general avoiders of length n + 1 is the sum over j from zero to n of binomial(n, j) times the primitive count of length j + 1."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("general-count-zero"),
                DeclarationHandle.Create(Module + ".general_count_zero"),
                H("general count zero"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("The unique general 1212-avoider of length zero is the empty word with exact alphabet of size zero."))),
                DescribeRole.Theorem))));
}
