using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology.StableCategory.JoinAttachments;

internal sealed class RelativeConeCentralRetriangulationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Topology/StableCategory/JoinAttachments/RelativeConeCentralRetriangulation";
    private const string Note = "D5/L/Topology/trureturing2026relativeconecovers";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Relative cones on central retriangulations",
        H("Relative cones on central retriangulations"),
        Blocks(Describe.Lean(
            DescribeId.Create("relative-cone-central-retriangulation-two-cover"),
            DeclarationHandle.Create($"{Module}.two_cover"),
            H("The two-arm central retriangulation admits a stable two-cover"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(LibraryNoteRef.Create(Note)),
            Blocks(Paragraph(Text(
                "The base has the listed core, central and arm facet forms with the specified vertex order. "
                + "Deleting the two greatest vertices allows every new vertex to fold to a vertex of the common ridge intersection. "
                + "The resulting faces lie in a single old ridge and contract to its endpoint. The relative cone retains the original triangulation."))),
            DescribeRole.Theorem))));
}
