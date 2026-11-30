using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class RelativeConeSelectorContractionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeSelectorContraction";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Selector contractions in the relative cone",
        H("Selector contractions in the relative cone"),
        Blocks(Describe.Lean(
            DescribeId.Create("relative-cone-radial-selector-contraction"),
            DeclarationHandle.Create($"{Module}.supported_vertex_selector_contracts"),
            H("Every supported selector contracts to the relative cone apex"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "In descending order of old support cardinality, replace selected old vertices by the exterior labels of their supports. "
                + "Each comparison is a mixed face in the actual relative cone. The final exterior flag can be joined to the apex."))),
            DescribeRole.Theorem),
        Describe.Lean(
            DescribeId.Create("relative-cone-depth-five-order-factors"),
            DeclarationHandle.Create($"{Module}.depth_five_cover_of_height_two_factors"),
            H("Two height-two order factors give a categorical cover at depth five"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "One round of simultaneous refinement adds three ambient and four parameter subdivisions. "
                + "The extra parameter subdivision is enough for both selector contractions. The initial order-complex and final lower-set constructions give ordinary depth five."))),
            DescribeRole.Theorem))));
}
