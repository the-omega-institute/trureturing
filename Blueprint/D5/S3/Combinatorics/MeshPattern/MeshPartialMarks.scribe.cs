using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.MeshPattern;

internal sealed class MeshPartialMarksDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/MeshPattern/MeshPartialMarks.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/gaokitaevlili2026separablemesh");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Partial markings in signed sums.",
        H("Partial markings in signed sums"),
        Blocks(
            Node("gao-1-meshpartialmarks", "Occupied-cell and rank transport", "blockSum_hull_and_order",
                "For arbitrary finite sets of marked positions in two permutation blocks, the occupied cells of their signed sum are the union of translated child cells. The left translation is (0,0) in a direct sum and (0,j) in a skew sum. The right translation is (i,i) in a direct sum and (i,0) in a skew sum. Here i and j are the numbers of left and right marks. The same translations hold for individual relative-cell coordinates, including those of the marks.")),
        []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
