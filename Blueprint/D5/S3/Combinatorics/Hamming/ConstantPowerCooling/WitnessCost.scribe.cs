using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class WitnessCostDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/WitnessCost.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The corrected edge inequality forces two lower bounds on irregular light costs.",
        H("Irregular light witnesses"),
        Blocks(
            Describe.Lean(DescribeId.Create("irregular-witness-cost"),
                DeclarationHandle.Create(Prefix + "irregular_witness_cost"),
                H("Low cost forces a unique witness"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Linear lower bounds on the two quadratic costs exclude four witnesses. "
                    + "Two or three witnesses require at least eight full neighbors, but their "
                    + "pair constraints then preclude the required edge count. For a single "
                    + "witness the corrected edge inequality gives the five cost tiers."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking"))]));
}
