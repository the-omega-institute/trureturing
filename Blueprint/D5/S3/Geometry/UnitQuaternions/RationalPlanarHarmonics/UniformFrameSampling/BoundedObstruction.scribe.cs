using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling;

internal sealed class BoundedObstructionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A bounded uniform frame tree cannot cancel the fourth rational moment",
        H("A bounded uniform frame tree cannot cancel the fourth rational moment"),
        Blocks(Describe.Lean(
            DescribeId.Create("uniform-frames-bounded-obstruction"),
            DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/UniformFrameSampling/BoundedObstruction.no_bounded_rational_phase_decoder"),
            H("A bounded uniform frame tree cannot cancel the fourth rational moment"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text("Clear the common coordinate denominator and apply the frozen integral panel theorem. Its divisor 2304 is a multiple of nine. Padding to the maximum depth gives a power of 64, which equals one modulo nine."))),
            DescribeRole.Theorem))));
}
