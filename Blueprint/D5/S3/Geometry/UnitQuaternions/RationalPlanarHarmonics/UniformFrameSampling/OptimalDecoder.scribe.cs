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
            Blocks(Paragraph(Text("Each output can occupy at most its exact floor count at a finite depth. Splitting the pending slots into 64 fresh addresses attains those counts at every depth. The remaining probabilities sum to 4351/4032."))),
            DescribeRole.Theorem))));
}
