using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class WitnessLinearDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/WitnessLinear.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Linear blocks and point degrees give both irregular light cost bounds.",
        H("Linear witness families"),
        Blocks(
            Describe.Lean(DescribeId.Create("witness-cost-from-linearity"),
                DeclarationHandle.Create(Prefix + "witness_cost_from_linearity"),
                H("From replication to pair coverage"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Deleting a full point from its eleven incident blocks produces disjoint "
                    + "ten-sets covering all points except that point and the excluded light. "
                    + "Counting incidences gives the trace budget. Each pair of blocks shares "
                    + "at most one point, so the sum of the full trace sizes exceeds their "
                    + "union size by at most the number of block pairs. These estimates supply "
                    + "the hypotheses of the ordered pair argument."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/WitnessPairCover"))]));
}
