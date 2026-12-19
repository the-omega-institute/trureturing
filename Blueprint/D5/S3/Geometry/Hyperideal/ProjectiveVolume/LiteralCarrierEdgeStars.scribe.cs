using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;

internal sealed class LiteralCarrierEdgeStarsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Literal sorted edge stars and endpoint fibres.",
        H("Literal sorted edge stars and endpoint fibres"),
        Blocks(
            Describe.Lean(DescribeId.Create("actual-endpoint-fibers"),
                DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/LiteralCarrierEdgeStars.actual_endpoint_fibers"),
                H("Within each literal owner star the generated endpoint seam fibers are the two vertex labels"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The existing carrier inventory supplies the interleaved sectors of each owner row. The seam relation consists of actual face moves across either of its two faces, with both sectors in that row and the vertex label preserved. The frozen two-step orbit audit and row partition imply connectivity of the owner sectors, and the intermediate face moves connect the remaining sectors. Consequently any two flags in one literal owner row with the first label in the complementary pair belong to the generated equivalence class exactly when the labels agree. Identifying this combinatorial endpoint relation with the geometric seam quotient is an additional obligation."))), DescribeRole.Theorem))));
}
