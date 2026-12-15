using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class ReplicationTenDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/ReplicationTen.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A second moment bound supplies points of replication ten.",
        H("Counting points for a two-block extension"),
        Blocks(
            Describe.Lean(DescribeId.Create("replication-ten-count"),
                DeclarationHandle.Create(Prefix + "replication_ten_count"),
                H("Counting points of replication ten"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Each block has a disjoint partner, so its replication sum is at most "
                    + "the block count plus nine. Summing gives an upper bound on the second "
                    + "moment. Every replication other than ten contributes at least one to "
                    + "the sum of squared deviations from ten."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("free-involution-pair"),
                DeclarationHandle.Create(Prefix + "free_involution_pair"),
                H("An extension without a marked point"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "A free involution cannot preserve an odd block. Each block is therefore "
                    + "disjoint from its image by linearity. For 104 through 111 blocks the "
                    + "count provides a point of replication ten, giving a disjoint pair of new blocks."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/FreeInvolutionExtension"))]));
}
