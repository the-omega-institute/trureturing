using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class ExteriorMissDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ExteriorMiss.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An exterior point misses every light point in a mutually missed set of size five to ten.",
        H("A common exterior miss"),
        Blocks(
            Describe.Lean(DescribeId.Create("common-exterior-miss"),
                DeclarationHandle.Create(Prefix + "common_exterior_miss"),
                H("Covering the blocks disjoint from the set"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "In a linear packing of 106 eleven-sets on 112 points, take a mutually missed set "
                    + "of size q containing a point of replication ten. Its twelve closed misses meet "
                    + "every block. The set itself meets at most ten times q blocks. If each of the "
                    + "remaining twelve minus q points covers some light point of the set, the common "
                    + "miss bound allows each to meet at most twelve minus q additional blocks. "
                    + "This accounts for fewer than 106 blocks for every q from five through ten."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CoveredCommonMisses")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwelvePointTransversal"))]));
}
