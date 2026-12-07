using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Permutation.WachsWeakOrder;

internal sealed class WachsBlockClosureDocument : IScribeDocumentDefinition
{
    private const string Root = "D5/S3/Combinatorics/Permutation/WachsWeakOrder/BlockClosure.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/PermutationPatterns/brentisentinelli2022wachs");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Block inversions in Wachs upper bounds", H("Block inversions in Wachs upper bounds"),
        Blocks(
            Describe.Lean(DescribeId.Create("wachs-blockclosure-blockedge-cotransitive"),
                DeclarationHandle.Create(Root + "blockEdge_coTransitive"), H("Cotransitivity of block edges"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A cross-block inversion or an edge from the singleton induces an edge on one side of every intermediate block."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wachs-blockclosure-blockclosure-forced"),
                DeclarationHandle.Create(Root + "blockClosure_forced"), H("Forced inversions along block paths"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("In any Wachs upper bound satisfying the record constraints, every path forces every inversion between positions of its endpoint blocks."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("wachs-blockclosure-exists-rank-blockclosure"),
                DeclarationHandle.Create(Root + "exists_rank_blockClosure"), H("Block ranking with maximal singleton"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The transitive closure determines the block ranking. Edges leave the singleton towards every later block, and no path enters it from an earlier block."))), DescribeRole.Theorem))));
}
