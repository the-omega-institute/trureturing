using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.PerfectMatchings.HollomSwap;

internal sealed class HollomSwapBlockColoringDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/PerfectMatchings/HollomSwap/BlockColoring.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sharp constructions for arbitrary hosts", H("Sharp constructions for arbitrary hosts"),
        Blocks(
            Paragraph(Text("Each block consists of the two vertices with the same block index. Internal colours control the matching profile. The four edges between two distinct blocks belong to two alternate pairings.")),
            Node("block", "Block", "block",
                "The unordered edge between the two vertices with the specified block index.", DescribeRole.Definition),
            Node("block-injective", "Block injective", "block_injective",
                "Different block indices determine different internal edges.", DescribeRole.Theorem),
            Node("blocks", "Blocks", "blocks",
                "The finite set of all internal edges, one for each of the m block indices.", DescribeRole.Definition),
            Node("perfect-blocks", "Perfect blocks", "perfect_blocks",
                "The internal edges form a perfect matching on Fin m times Bool for every natural m.", DescribeRole.Theorem),
            Node("mem-blocks-iff", "Mem blocks iff", "mem_blocks_iff",
                "An unordered edge belongs to the block matching exactly when it is the internal edge of some block index.", DescribeRole.Theorem),
            Node("color-by-blocks", "Color by blocks", "colorByBlocks",
                "Use label l on edges within a block, and g on endpoints in distinct blocks after ordering the block indices increasingly.", DescribeRole.Definition),
            Node("color-by-blocks-block", "Color by blocks block", "colorByBlocks_block",
                "The internal edge of a block has the supplied label of that block.", DescribeRole.Theorem),
            Node("color-by-blocks-of-lt", "Color by blocks of lt", "colorByBlocks_of_lt",
                "When the block indices are already in strictly increasing order, the colour of the edge is the supplied cross-edge value g at those vertices.", DescribeRole.Theorem),
            Node("dev-blocks", "Dev blocks", "dev_blocks",
                "The deviation of the block matching at colour i is the number of block labels equal to i, minus n.", DescribeRole.Theorem),
            Node("strict-blocks", "Strict blocks", "strict_blocks",
                "If for every increasingly ordered pair of block indices and every pair of endpoint bits the sum of the absolute updated deviations exceeds the original score, the block matching is strict. The update removes the two internal labels and inserts the two cross-edge colours of the selected pairing.", DescribeRole.Theorem),
            Node("plain-label", "Plain label", "plainLabel",
                "Label each block by its index except that the block indexed by the chosen deficit colour is labelled with the chosen surplus colour.", DescribeRole.Definition),
            Node("dev-plain-label", "Dev plain label", "dev_plainLabel",
                "For distinct surplus and deficit labels, at n equal to one the integer size of a label fibre minus one is the indicator of the surplus label minus the indicator of the deficit label.", DescribeRole.Theorem),
            Node("score-profile", "Score profile", "score_profile",
                "For distinct s and d, if the deviation at each colour of the block matching is the indicator of s minus the indicator of d, the score is two.", DescribeRole.Theorem),
            Node("sum-shift-eq-zero", "Sum shift eq zero", "sum_shift_eq_zero",
                "For a finite integer profile of sum zero, subtracting two colour indicators and adding two colour indicators preserves sum zero. The four colours may repeat.", DescribeRole.Theorem),
            Node("large-coordinate-strict", "Large coordinate strict", "large_coordinate_strict",
                "If a finite integer profile sums to zero and one coordinate is at least two, its sum of absolute values is greater than two.", DescribeRole.Theorem),
            Node("rainbow-witness", "Rainbow witness", "rainbow_witness",
                "For every k, label Fin k blocks by their own indices. If complementing both endpoint bits preserves every cross-edge colour, the block matching is strict with score zero at target one.", DescribeRole.Theorem),
            Node("unrestricted-attained", "Unrestricted attained", "unrestricted_attained",
                "For every natural k there is a colouring of Fin k times Bool and a strict perfect matching at target one. Its score is zero for k at most two and two otherwise. The arbitrary-host theorem uses this construction for positive k.", DescribeRole.Theorem)),
        []));

    private static DocumentBlock Node(string id, string title, string declaration,
        string prose, DescribeRole role) => Describe.Lean(
        DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration), H(title),
        StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
        Blocks(Paragraph(Text(prose))), role);
}
