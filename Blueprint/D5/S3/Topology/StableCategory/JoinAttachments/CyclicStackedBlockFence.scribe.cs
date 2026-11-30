using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class CyclicStackedBlockFenceDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedBlockFence";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Complement comparison rows in the cyclic base",
        H("Complement comparison rows in the cyclic base"),
        Blocks(Describe.Lean(
            DescribeId.Create("cyclic-stacked-block-fence-generator"),
            DeclarationHandle.Create($"{Module}.generator_exists"),
            H("Crossing edges and large supports generate the complement"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "A face outside the small-face complex contains either an edge between nonconsecutive blocks or a large support in an adjacent pair."))),
            DescribeRole.Theorem),
            Describe.Lean(
            DescribeId.Create("cyclic-stacked-block-fence-lands"),
            DeclarationHandle.Create($"{Module}.rows_land"),
            H("The comparison union is a face and its endpoint is in the anchor cycle"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "A lifted facet chart recovers the generator selection and transports the facet-local bound back to the prescribed cyclic base."))),
            DescribeRole.Theorem))));
}
