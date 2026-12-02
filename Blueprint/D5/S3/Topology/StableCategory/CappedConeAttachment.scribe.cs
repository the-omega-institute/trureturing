using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class CappedConeAttachmentDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/CappedConeAttachment";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Categorical colours on an attached capped cone",
        H("Categorical colours on an attached capped cone"),
        Blocks(Describe.Lean(
            DescribeId.Create("categorical-capped-cone-attachment"),
            DeclarationHandle.Create($"{Module}.extends_categorical_partition"),
            H("A simplex gluing extends both categorical colours"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
            Blocks(Paragraph(Text("Use the same apex for the bridge and the core. A new red face "
                + "in that part meets the gate, and faces outside it contain a private cap mark. "
                + "These are the conditions for the relative red contraction."))),
            DescribeRole.Theorem))));
}
