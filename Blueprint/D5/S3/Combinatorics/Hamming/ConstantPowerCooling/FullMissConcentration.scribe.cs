using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class FullMissConcentrationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FullMissConcentration.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Double blocks limit the number of outside points missed by full points.",
        H("Concentration of uncovered pairs"),
        Blocks(
            Describe.Lean(DescribeId.Create("full-miss-concentration"),
                DeclarationHandle.Create(Prefix + "full_miss_concentration"),
                H("One outside miss per double block"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "In the twelve-point configuration of Research 23, a point of replication eleven missing "
                    + "an outside point lies on a double block. Every block disjoint from that double contains "
                    + "the missed point. Two distinct light points with no covered neighbors in the set "
                    + "supply two distinct disjoint partners, whose intersection has size at most one. "
                    + "Thus two or three doubles allow at most two or three such outside points, respectively."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwelvePointTransversal"))]));
}
