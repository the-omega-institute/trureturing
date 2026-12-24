using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hamming.ConstantPowerCooling;

internal sealed class OrbitCoverDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Hamming/ConstantPowerCooling/OrbitCover.";
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A conditional bound for packings with a free involution.",
        H("Partial classification of quotient rows"),
        Blocks(
            Describe.Lean(DescribeId.Create("exclude-full"),
                DeclarationHandle.Create(Prefix + "exclude_full"),
                H("Excluding a full packing under the row cover hypothesis"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Assume every quotient design with the specified parameters contains "
                    + "at least 48 rows from one listed support under a common column labelling. "
                    + "Choose a lift of each labelled orbit. Applying the involution to an "
                    + "incidence gives its paired incidence. The paired bound permits only 47 rows."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("orbit-cover-bound"),
                DeclarationHandle.Create(Prefix + "orbit_cover_bound"),
                H("The conditional 102-block bound"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Point degrees bound the family size by 112. Odd block size forces the "
                    + "blocks into pairs. Above 102 there are at least 104 blocks and an "
                    + "invariant completion exists, contradicting the preceding exclusion "
                    + "under the same row cover hypothesis."))),
                DescribeRole.Theorem)),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/InvolutionQuotient")),
         DocumentEdge.Dependency.Create(GidRef.Create("D5/S3/Combinatorics/Hamming/ConstantPowerCooling/PairedIncidence"))]));
}
