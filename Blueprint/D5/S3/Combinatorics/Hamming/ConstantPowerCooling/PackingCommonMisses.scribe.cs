using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class PackingCommonMissesDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PackingCommonMisses.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The two replication numbers bound the common nonneighbors of an uncovered pair.",
        H("Common nonneighbors in a uniform packing"),
        Blocks(
            Describe.Lean(DescribeId.Create("packing-common-misses"),
                DeclarationHandle.Create(Prefix + "packedGraph_common_misses"),
                H("Counting intersections of incident blocks"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Let x and y be distinct points lying in no common block. The blocks have size k "
                    + "and any two distinct blocks intersect in at most one point. Each common neighbor "
                    + "lies in the intersection of a block through x and a block through y. The number "
                    + "of common neighbors is therefore at most the product of the replication numbers. "
                    + "By inclusion and exclusion, any set of common nonneighbors plus the two degrees "
                    + "has size at most the number of points plus that product. Each degree equals "
                    + "(k - 1) times the corresponding replication number."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("packing-common-misses-112"),
                DeclarationHandle.Create(Prefix + "packedGraph_common_misses_112"),
                H("The bound for eleven-element blocks on 112 points"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "When the replication numbers are ten minus a and ten minus b for natural a and b, "
                    + "the common nonneighbors number at most twelve plus the product of a and b. "
                    + "The count may include x and y. Research 23 applies this estimate to unions of "
                    + "exceptional members containing the pair."))), DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CliquePacking"))]));
}
