using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class WitnessPairCoverDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/WitnessPairCover.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An ordered pair cover supplies the edge inequality for irregular light costs.",
        H("Pairs touching full points"),
        Blocks(
            Describe.Lean(DescribeId.Create("witness-cost-from-cover"),
                DeclarationHandle.Create(Prefix + "witness_cost_from_cover"),
                H("Allowing repeated traces"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Count ordered pairs of distinct neighbors with at least one full endpoint. "
                    + "A cover gives a lower bound on their total count across traces. "
                    + "Subtracting twice the trace size minus two per trace leaves a nonpositive "
                    + "contribution from each ordinary trace. The remaining witness scores "
                    + "satisfy the edge inequality needed for both cost bounds."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/WitnessCost"))]));
}
