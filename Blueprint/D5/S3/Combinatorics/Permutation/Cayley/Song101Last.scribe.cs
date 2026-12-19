using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song101LastDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song101Last";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Last-position decomposition of 1112 avoidance",
        H("Last-position decomposition of 1112 avoidance"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("lastpositiondecomposition"),
                DeclarationHandle.Create(Module + ".lastPositionDecomposition"),
                H("The two branches at the last rank"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(
                    Paragraph(Text("Fix the length n + 1 and the exact maximum k. For each last rank a, the mask selects the old positions of smaller rank. Those positions give a small-block word on a ranks. On the complement, ranks start at a + 1 when the last position is a singleton and at a when it rejoins the first upper block. The inverse restores the old positions and appends a.")),
                    Paragraph(Text("The containment test splits into the small-block condition below the cut and 1112 avoidance above it. The upper word in the joining branch has positive rank and is surjective, so its first block has a position. The two upper grades are k − a − 1 and k − a. This is the exact-grade form of Song §6."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("count1112-succ"),
                DeclarationHandle.Create(Module + ".count1112_succ"),
                H("The binomial convolution"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(
                    Paragraph(Text("Count the two fibers at each a and group masks by size j. Choosing a mask has multiplicity binomial(n, j). The number of objects on the mask is the small-block count at length j and grade a. The sum on the complement has length n − j and the two upper grades."))),
                DescribeRole.Theorem))));
}
