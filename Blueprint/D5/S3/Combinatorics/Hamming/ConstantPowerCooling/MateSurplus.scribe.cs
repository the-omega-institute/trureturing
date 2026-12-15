using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class MateSurplusDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/MateSurplus.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A disjoint mate forces an exact incidence count for ten misses.",
        H("Counting the misses of a point of replication ten"),
        Blocks(
            Describe.Lean(DescribeId.Create("mate-surplus"),
                DeclarationHandle.Create(Prefix + "mate_surplus"),
                H("Intersections outside the pencil"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Any block outside the pencil meets at most ten pencil blocks. "
                    + "If it contains the mate, the disjoint partner reduces that limit to nine. "
                    + "Either way it meets the ten-set of other misses. Counting incidences gives "
                    + "a total of 110 for block count, intersection surplus and deficits from ten. "
                    + "At 104 or more blocks the ten-set bound limits surplus to two."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TenSetSurplus"))]));
}
