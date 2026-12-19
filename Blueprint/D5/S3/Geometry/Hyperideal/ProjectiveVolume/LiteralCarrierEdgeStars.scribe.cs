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
                Blocks(Paragraph(Text("The existing carrier inventory supplies the sorted sectors of each owner row. A seam relates two endpoint flags on consecutive sectors, using the literal face move in the forward direction and retaining the complementary vertex label. The private finite check establishes these moves on every listed row. The Lean theorem proves that any two flags in a fixed literal owner row, with labels in the complementary pair, belong to the same generated equivalence class exactly when their labels agree. Connectivity follows by traversing the consecutive list indices. The 25 rows cover 960 edge occurrences and have 1920 flags in the independently replayed inventory. This is the combinatorial endpoint relation; identifying it with the geometric seam quotient is an additional obligation."))), DescribeRole.Theorem))));
}
