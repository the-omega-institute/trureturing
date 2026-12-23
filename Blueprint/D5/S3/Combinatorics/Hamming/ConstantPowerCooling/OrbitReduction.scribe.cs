using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class OrbitReductionDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitReduction.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "From a fixed point to cyclic rows.",
        H("Choosing coordinates"),
        Blocks(
            Describe.Lean(DescribeId.Create("orbit-reduction"),
                DeclarationHandle.Create(Prefix + "orbit_reduction"),
                H("Power charts and exterior representatives"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every nonidentity element has order seven. Its powers give additive coordinates for the action. A fixed point rules out empty traces, so the two exterior partitions provide representatives in every fiber. Pulling offsets back along the power bijection preserves cardinalities. The intersection formula then applies to every choice of moving point representatives."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitDifferences"))]));
}
