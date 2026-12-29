using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.RotationAvoidance;

internal sealed class ArcherBlockOverlapDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/RotationAvoidance/ArcherBlockOverlap.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/archer2024pattern");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A nonidentity word in both increasing classes is determined by a single exchange of adjacent value intervals.",
        H("Adjacent interval swaps in the overlap"),
        Blocks(
            Node("archer-block-overlap-cuts", "Cuts of an adjacent interval swap", "AdjacentIntervalSwapCuts",
                "For a word of size n, three natural numbers a < b < c with c at most n delimit the two nonempty value intervals [a, b) and [b, c). Labels and positions start at zero.", DescribeRole.Definition),
            Node("archer-block-overlap-position-cut", "Position cut after the swap", "positionCut",
                "The two exchanged blocks meet at position a + (c - b), since the upper interval of length c - b now comes first.", DescribeRole.Definition),
            Node("archer-block-overlap-word", "Permutation word of the swap", "word",
                "Read the labels below a, the upper interval [b, c), the lower interval [a, b), and the labels from c onward, in that order. Each of the four lists is increasing.", DescribeRole.Definition),
            Node("archer-block-overlap-inversions", "Inversions of the swap word", "word_inversion_iff",
                "Writing p for the position cut, a pair of positions i, j is an inversion exactly when i lies in [a, p) and j lies in [p, c). The inversions record all crossings between the exchanged blocks.", DescribeRole.Theorem),
            Node("archer-block-overlap-root", "When the swap word begins at zero", "word_zero_iff",
                "At positive size the swap word begins with its minimum label zero exactly when a is positive.", DescribeRole.Theorem),
            Node("archer-block-overlap-avoids-three", "When the successor avoids a decreasing triple", "avoidsDecreasing_three_iff",
                "For a swap word beginning at zero, the permutation sending each label to its cyclic successor avoids a decreasing subsequence of length three exactly when c = n and b = a + 1.", DescribeRole.Theorem),
            Node("archer-block-overlap-avoids-four", "When the successor avoids a decreasing quadruple", "avoidsDecreasing_four_iff",
                "For a swap word beginning at zero, its one-line successor permutation avoids a decreasing subsequence of length four exactly when c = n or both exchanged intervals have length one.", DescribeRole.Theorem),
            Node("archer-block-overlap-unique-swap", "Unique swap in the nonidentity overlap", "nonidentity_overlap_iff_unique_swap",
                "A permutation is nonidentity, splits at a position into two increasing blocks, and interleaves two increasing consecutive value intervals exactly when it is the word of a unique adjacent interval swap. The extreme inversion positions recover the two outer cuts and the position cut, which together recover the middle value cut.", DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
