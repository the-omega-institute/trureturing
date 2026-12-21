using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances.SixAdjacency;

internal sealed class TransverseBlocksDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/SixAdjacency/TransverseBlocks.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Removing blocks that repeat a copy.",
        H("Removing blocks that repeat a copy"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("six-adjacency-discarded-blocks"),
                DeclarationHandle.Create(Owner + "discarded_blocks_bound"),
                H("Loss from repeated copies"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For a packing whose blocks meet pairwise in at most one point, at most 36 blocks per copy "
                    + "fail to meet all copies at most once. Charge each discarded block to a pair of its points "
                    + "within a single copy. The packing condition makes these charges distinct, and a nine-point "
                    + "copy contains 36 pairs."))),
                DescribeRole.Theorem)),
        []));
}
