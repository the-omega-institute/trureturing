using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Compositions;

internal sealed class PrellbergRankPacketsDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Compositions/PrellbergRankPackets.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rank-preserving transport of labeled intervals into packets.",
        H("Packets from balanced interval endpoints"),
        Blocks(
            Describe.Lean(DescribeId.Create("packet-equivalence"),
                DeclarationHandle.Create(Owner + "packetEquiv"),
                H("Transport and packet indices"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "Within each residue class modulo the packet size m, match starts to "
                    + "exclusive ends by sorting the endpoints by rank and then by label. "
                    + "The prefix inequalities ensure each matched end is at or after its "
                    + "start. Thus the new lengths are nonnegative and divisible by m. "
                    + "The old and new active counts at each rank agree because their start "
                    + "and end multisets agree. Matching by active label order at that rank "
                    + "gives a bijection, and Euclidean division with the packet size indexes "
                    + "each transported vertex by its run, packet and offset."))),
                DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("packet-rank"),
                DeclarationHandle.Create(Owner + "packetEquiv_rank"),
                H("Rank in packet coordinates"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "For any original vertex mapped to label i, packet index b and offset j, "
                    + "its rank is start(i)+m b+j. The transport keeps the rank fixed, "
                    + "and the two indices recover the displacement from start(i)."))),
                DescribeRole.Theorem))));
}
