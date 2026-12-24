using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class FiveGroupBoundDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FiveGroupBound.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Weighted pair counts rule out five groups satisfying the light neighborhood bounds.",
        H("Five light neighborhoods"),
        Blocks(
            Describe.Lean(DescribeId.Create("five-group-obstruction"),
                DeclarationHandle.Create(Prefix + "five_group_obstruction"),
                H("Counting repeated heavy points"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For each heavy point count how many of the five groups contain it. "
                    + "A quadratic correction vanishes at multiplicities two and three. "
                    + "Summing it bounds the number of repeated labels and restricts the "
                    + "possible group sizes. In every remaining case the required shared "
                    + "weight exceeds the upper bound obtained by counting pairs at each point."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking"))]));
}
