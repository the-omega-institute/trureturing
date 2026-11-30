using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class CyclicStackedBlockLocalDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedBlockLocal";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Complement supports in individual facet windows",
        H("Complement supports in individual facet windows"),
        Blocks(Describe.Lean(
            DescribeId.Create("cyclic-stacked-block-local-support"),
            DeclarationHandle.Create($"{Module}.facet_local_support"),
            H("The comparison rows fit in the final pair of blocks"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "When a generator omits the earlier anchor, its size forces the window to start at the first block. Otherwise the final two anchors add at most one vertex in the three-boundary case."))),
            DescribeRole.Theorem))));
}
