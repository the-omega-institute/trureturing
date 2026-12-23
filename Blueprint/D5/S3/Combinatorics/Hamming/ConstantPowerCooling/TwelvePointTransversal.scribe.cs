using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class TwelvePointTransversalDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/TwelvePointTransversal.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A point of replication ten can force a twelve-point set to meet every block.",
        H("A twelve-point transversal"),
        Blocks(
            Describe.Lean(DescribeId.Create("light-transversal"),
                DeclarationHandle.Create(Prefix + "light_point_transversal"),
                H("Every block meets the set"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "On 112 points take a linear packing of eleven-sets. Suppose a point in the twelve-point "
                    + "set lies on ten blocks and has no covered neighbor in the set. Those ten blocks cover "
                    + "all hundred outside points. A block avoiding the set could take at most one point from "
                    + "each of the ten blocks, contradicting its size."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("incidence-counts"),
                DeclarationHandle.Create(Prefix + "transversal_incidence_counts"),
                H("Counting single and double intersections"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Suppose each of 106 blocks meets the set in at most two points. If m meet it twice, "
                    + "then 106 minus m meet it once and the excess sum on the set is fourteen minus m. "
                    + "For each outside point the number of misses in the set plus its replication and "
                    + "its incident double count equals twelve. Research 23 uses the cases m = 2 and m = 3."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking"))]));
}
