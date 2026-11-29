using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class SupportedVertexFoldDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relative contraction after dominated-vertex deletions",
        H("Relative contraction after dominated-vertex deletions"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("dominated-deletions-give-relative-fence"),
                DeclarationHandle.Create("D5/S3/Topology/StableCategory/SupportedVertexFold.relative_fence_of_deletions"),
                H("Dominated-vertex deletions preserve a relative contraction"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
                Blocks(Paragraph(Text("For a deletion, compare inclusion and vertex replacement through their union. Compose the resulting fences while fixing each face supported on the final vertices."))),
                DescribeRole.Theorem))));
}
