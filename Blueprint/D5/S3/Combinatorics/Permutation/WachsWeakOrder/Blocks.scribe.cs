using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.WachsWeakOrder;

internal sealed class WachsBlocksDocument : IScribeDocumentDefinition
{
    private const string Root = "D5/S3/Combinatorics/Permutation/WachsWeakOrder/Blocks.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/brentisentinelli2022wachs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Wachs permutations and their position blocks", H("Wachs permutations and their position blocks"),
        Blocks(
            Describe.Lean(DescribeId.Create("wachs-blocks-iswachs-iff-inv-position-dist"),
                DeclarationHandle.Create(Root + "isWachs_iff_inv_position_dist"), H("Inverse-position distances"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For each nonfinal value, the two inverse images are distinct. Their distance is at most one exactly when their positions are adjacent."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wachs-blocks-iswachs-iff-blocks"),
                DeclarationHandle.Create(Root + "isWachs_iff_blocks"), H("Consecutive pairs around the singleton"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The largest value occupies an odd position in one-based numbering. The positions before and after it split into consecutive pairs, each carrying two paired values."))), DescribeRole.Theorem))));
}
