using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class DevelopedEdgeAtlasDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Developed edge charts from single winding and exact seam fibers",
        H("Developed edge charts from single winding and exact seam fibers"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-developed-edge-quotient-chart"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/DevelopedEdgeAtlas.compact_developed_chart"),
                H("Exact fibers of the compact developing map give a homeomorphic quotient chart"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The sector cover and seam collision criteria distinguish a single winding from identity return with overlap. The actual finite carrier instantiation is separate."))), DescribeRole.Theorem))));
}
