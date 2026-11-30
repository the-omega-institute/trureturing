using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class CyclicStackedBlockProfileDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/CyclicStackedBlockProfile";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Periodic block profiles",
        H("Periodic block profiles"),
        Blocks(Describe.Lean(
            DescribeId.Create("cyclic-stacked-periodic-block-address"),
            DeclarationHandle.Create($"{Module}.block_period"),
            H("Block addresses translate by the number of blocks"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "Translating by one circuit preserves the position inside each block. The anchor therefore has a well-defined label in the cyclic complex."))),
            DescribeRole.Theorem),
            Describe.Lean(
            DescribeId.Create("cyclic-stacked-balanced-block-profile"),
            DeclarationHandle.Create($"{Module}.balancedProfile"),
            H("An even admissible profile exists in the balanced range"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "Use the floor partition and its consecutive width estimates to build a profile for every parameter pair in the stated range."))),
            DescribeRole.Theorem))));
}
