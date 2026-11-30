using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class RelativeConeElementaryCollapseDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeElementaryCollapse";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Elementary collapse of a relative derived cone",
        H("Elementary collapse of a relative derived cone"),
        Blocks(Describe.Lean(
            DescribeId.Create("relative-cone-restricted-exterior-elementary-collapse"),
            DeclarationHandle.Create($"{Module}.exists_oldRestriction_exterior_sequence"),
            H("The prescribed old supports can be removed by elementary collapses"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "Restrict old supports to any lower set containing the empty face. "
                + "In decreasing order of old support size and flag size, pair each face with the face "
                + "obtained by adjoining the exterior label of its old support. "
                + "Each pair is free when removed, and every pure exterior face survives."))),
            DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("relative-cone-actual-apex-elementary-collapse"),
                DeclarationHandle.Create($"{Module}.exists_relativeDerived_apex_sequence"),
                H("The first relative derived cone collapses to its actual apex"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
                Blocks(Paragraph(Text(
                    "After the first phase, the surviving simplices are chains of exterior labels. "
                    + "The exterior label indexed by the singleton apex is their common cone vertex. "
                    + "A second sequence of free pairs leaves that literal vertex."))),
                DescribeRole.Theorem))));
}
