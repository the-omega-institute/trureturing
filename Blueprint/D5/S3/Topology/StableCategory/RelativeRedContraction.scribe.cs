using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory;

internal sealed class RelativeRedContractionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/RelativeRedContraction";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Red contraction through an attaching simplex",
        H("Red contraction through an attaching simplex"),
        Blocks(Describe.Lean(
            DescribeId.Create("categorical-red-cap-attachment"),
            DeclarationHandle.Create($"{Module}.categorical_of_cap_attachment"),
            H("Red categoricity extends through a simplex gate"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(
                LibraryNoteRef.Create("D5/L/Topology/trureturing2026trianglefreedualblocks")),
            Blocks(Paragraph(Text("Raise the faces above each private mark to its cap. "
                + "Intersect new faces with the gate and then send them to the gate, while fixing "
                + "old red faces. Detached cap intervals move independently to the old endpoint."))),
            DescribeRole.Theorem))));
}
