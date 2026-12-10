using static StrataLint.Scribe.DefinitionDsl;
namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.Hyperideal.ProjectiveVolume;
internal sealed class LiteralCarrierEdgeStarsDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Literal 160-carrier edge stars and endpoint fibers",
        H("Literal 160-carrier edge stars and endpoint fibers"), Blocks(
            Describe.Lean(DescribeId.Create("cfmp-literal-carrier-edge-star"), DeclarationHandle.Create("D5/S3/Geometry/Hyperideal/ProjectiveVolume/LiteralCarrierEdgeStars.consecutive_endpoint_flags"),
                H("Every literal consecutive seam preserves its ordered endpoint flag"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The actual 160-cell gluing permutations and orbit rows are replayed through the literal edge link tours."))), DescribeRole.Theorem))));
}
