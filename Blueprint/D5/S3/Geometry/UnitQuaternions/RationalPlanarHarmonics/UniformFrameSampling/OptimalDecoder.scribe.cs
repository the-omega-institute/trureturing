using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.UniformFrameSampling;

internal sealed class OptimalDecoderDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Minimum mean for ten-phase uniform frame sampling",
        H("Minimum mean for ten-phase uniform frame sampling"),
        Blocks(Describe.Lean(
            DescribeId.Create("uniform-frames-optimal-exact"),
            DeclarationHandle.Create("D5/S3/Geometry/UnitQuaternions/RationalPlanarHarmonics/UniformFrameSampling/OptimalDecoder.optimal_exact_sampler"),
            H("Minimum mean for ten-phase uniform frame sampling"),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(
                Paragraph(Text(
                    "The observer draws independent uniform 64-way frames. A frame is a block of "
                    + "six independent fair bits. The frozen binary-cylinder bound applies at "
                    + "the end of each complete frame. The constructed decoder attains its "
                    + "minimum unresolved probability at every depth.")),
                Paragraph(Text(
                    "The labels and rational masses are the frozen FiniteReader.phaseCoordinates "
                    + "and FiniteReader.targetMass. In that order their ten numerator weights are "
                    + "358, 288, 204, 204, 300, 300, 225, 225, 100, and 100, with denominator "
                    + "2304. This is the radius-five panel used in the frozen "
                    + "Attainment.four_harmonics_attained proof.")),
                Paragraph(Text(
                    "The unresolved probability is one before any draw, 5/64 after one frame, "
                    + "and four divided by 64 to the power of the depth from the second "
                    + "frame onward. Summing these probabilities gives the mean 4351/4032."))),
            DescribeRole.Theorem))));
}
