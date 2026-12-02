using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.WachsWeakOrder;

internal sealed class WachsBlockIndexDocument : IScribeDocumentDefinition
{
    private const string Root = "D5/S3/Combinatorics/Permutation/WachsWeakOrder/BlockIndex.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/brentisentinelli2022wachs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Block indices around an odd singleton", H("Block indices around an odd singleton"),
        Blocks(
            Describe.Lean(DescribeId.Create("wachs-blockindex-blockof-mono"),
                DeclarationHandle.Create(Root + "blockOf_mono"), H("The block index is monotone"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Reading positions in order gives a nondecreasing sequence of block indices."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wachs-blockindex-blockof-blockhead"),
                DeclarationHandle.Create(Root + "blockOf_blockHead"), H("Each block head has its prescribed index"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The head of each block accounts for the missing position in the singleton block. It selects a representative of that block."))), DescribeRole.Theorem))));
}
