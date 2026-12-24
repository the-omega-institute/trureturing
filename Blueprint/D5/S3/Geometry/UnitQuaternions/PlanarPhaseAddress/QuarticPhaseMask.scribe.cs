using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.PlanarPhaseAddress;

internal sealed class QuarticPhaseMaskDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Fourth moments of masked phases",
        H("Fourth moments of masked phases"),
        Blocks(Describe.Lean(
            DescribeId.Create("quartic-masked-order-contrast"),
            DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/PlanarPhaseAddress/QuarticPhaseMask.averageContrast_eq"),
            H("A shared uniform quarter-turn mask leaves only the fourth off-diagonal moments"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Averaging four powers of the imaginary unit cancels all differences of degree one, two and three. The diagonal depends only on the common total probability. The two remaining corners carry the fourth moment and its conjugate."))),
            DescribeRole.Theorem))));
}
