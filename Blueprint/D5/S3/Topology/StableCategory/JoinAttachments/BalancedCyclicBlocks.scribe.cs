using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class BalancedCyclicBlocksDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/BalancedCyclicBlocks";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Balanced consecutive blocks",
        H("Balanced consecutive blocks"),
        Blocks(Describe.Lean(
            DescribeId.Create("balanced-cyclic-block-window-lengths"),
            DeclarationHandle.Create($"{Module}.sum_bounds"),
            H("The lengths of consecutive blocks differ by at most one"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "Floor division expresses the length of a block interval as its average rounded down or up."))),
            DescribeRole.Theorem),
            Describe.Lean(
            DescribeId.Create("balanced-cyclic-block-width-bounds"),
            DeclarationHandle.Create($"{Module}.balanced_lengths"),
            H("The balanced widths satisfy the pair and triple bounds"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "An admissible even block count makes each pair fit in a facet window and each triple at least as long as that window."))),
            DescribeRole.Theorem))));
}
