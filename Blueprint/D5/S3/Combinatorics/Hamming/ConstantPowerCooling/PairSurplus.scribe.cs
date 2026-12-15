using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class PairSurplusDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PairSurplus.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A covered pair forces surplus in block intersections.",
        H("Counting neighbors in a missed set"),
        Blocks(
            Describe.Lean(DescribeId.Create("covered-pair-surplus"),
                DeclarationHandle.Create(Prefix + "covered_pair_surplus"),
                H("Charging the neighbors of a covered pair"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "From each block meeting either endpoint, remove the first endpoint it contains. "
                    + "The remaining intersections cover the second endpoint and every other neighbor "
                    + "except possibly the first endpoint. An outside common miss compensates for "
                    + "that endpoint when applying the common-miss bound."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoveredCommonMisses"))]));
}
