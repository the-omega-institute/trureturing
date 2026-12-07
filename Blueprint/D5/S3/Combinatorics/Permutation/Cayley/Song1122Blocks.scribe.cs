using StrataLint.Scribe;
using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.Cayley;

internal sealed class Song1122BlocksDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Permutation/Cayley/Song1122Blocks";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Counting subsets across disjoint blocks.",
        H("Counting subsets across disjoint blocks"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("card-blockmask"),
                DeclarationHandle.Create(Module + ".card_blockMask"),
                H("Choosing positions by block"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create("D5/L/PermutationPatterns/song2026cayley")),
                Blocks(Paragraph(Text("For four pairwise disjoint finite blocks, choose prescribed numbers of positions in the first three and keep every position in the fourth. Intersections with the first three blocks give an equivalence with the product of the three fixed-size subset types. The cardinality is the product of their binomial coefficients."))),
                DescribeRole.Theorem))));
}
