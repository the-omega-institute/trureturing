using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class ThresholdWitnessDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ThresholdWitness.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Residual weight bounds the number of blocks reaching a positive threshold.",
        H("Threshold witnesses"),
        Blocks(
            Describe.Lean(DescribeId.Create("threshold-witness-bound"),
                DeclarationHandle.Create(Prefix + "threshold_witness_bound"),
                H("Counting truncated weight by points"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Removing a common point leaves disjoint sets. If the point belongs to the "
                    + "distinguished block, these sets also avoid that entire block. Dividing "
                    + "the available weight by the shortfall bounds the number of incidences. "
                    + "Truncating each point weight at the threshold preserves the required "
                    + "block minimum, so summing by points gives the claimed bound."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking"))]));
}
