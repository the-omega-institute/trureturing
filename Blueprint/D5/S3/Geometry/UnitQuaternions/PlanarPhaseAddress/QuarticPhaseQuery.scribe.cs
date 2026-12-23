using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress;

internal sealed class QuarticPhaseQueryDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fourth-moment discrimination",
        H("Fourth-moment discrimination"),
        Blocks(Describe.Lean(
            DescribeId.Create("quartic-observable-bound"),
            DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/QuarticPhaseQuery.four_query_upper"),
            H("The fourth moment difference bounds four-query sensitivity"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("For a Hermitian contraction, the surviving cross term is bounded by the product of the two extreme coefficient norms. Unit total squared coefficient mass bounds that product by one half."))),
            DescribeRole.Theorem))));
}
