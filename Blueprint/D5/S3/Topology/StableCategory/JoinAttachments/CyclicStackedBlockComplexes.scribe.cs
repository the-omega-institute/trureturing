using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class CyclicStackedBlockComplexesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedBlockComplexes";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Small faces and anchor cycles",
        H("Small faces and anchor cycles"),
        Blocks(Describe.Lean(
            DescribeId.Create("cyclic-stacked-block-complex-fold"),
            DeclarationHandle.Create($"{Module}.fold_small"),
            H("The small-face complex folds into the anchor cycle"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "The faces of the small-face complex meet at most two consecutive blocks in a window. Folding sends each vertex to its block anchor."))),
            DescribeRole.Theorem),
            Describe.Lean(
            DescribeId.Create("cyclic-stacked-anchor-cycle-in-base"),
            DeclarationHandle.Create($"{Module}.anchorCycle_le"),
            H("Consecutive anchors form a subcomplex of the original base"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "Each anchor edge fits in a facet window by the bound on consecutive widths."))),
            DescribeRole.Theorem))));
}
