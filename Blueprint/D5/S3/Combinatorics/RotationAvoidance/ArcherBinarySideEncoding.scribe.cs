using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.RotationAvoidance;

internal sealed class ArcherBinarySideEncodingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/RotationAvoidance/ArcherBinarySideEncoding.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/PermutationPatterns/archer2024pattern");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Sorting by bit gives the positional decoder. Inverting the decoded word gives the value-interval decoder.",
        H("Binary Encodings of Rooted Permutation Words"),
        Blocks(
            Node("order", "Positional bit order", "POrder",
                "A word has the positional bit order if it lists the zero-labeled values in increasing order "
                + "and then the one-labeled values in increasing order. The inverse word gives the position of each value.",
                DescribeRole.Definition),
            Node("crossing", "Crossing bits", "Crosses",
                "The bits cross if some one-labeled value is smaller than a zero-labeled value.",
                DescribeRole.Definition),
            Node("nonidentity", "Crossing detects a nonidentity word", "pOrder_ne_identity_iff_crosses",
                "A word in positional bit order differs from the identity exactly when the bits cross. "
                + "Sorting reverses the order of the two labels in a crossing.", DescribeRole.Theorem),
            Node("descent-cut", "A descent determines the cut", "positionBlock_cut_eq_of_adjacentDescent",
                "If a cut makes both position blocks increasing, an adjacent descent must straddle it. "
                + "The cut index is the index of the right endpoint of the descent.", DescribeRole.Theorem),
            Node("unique-descent", "Unique descent of a nonidentity two-block word",
                "existsUnique_adjacentDescent_of_positionBlocks",
                "Every nonidentity word with two increasing position blocks has exactly one adjacent descent.",
                DescribeRole.Theorem),
            Node("order-cut", "Cut description of positional bit order", "pOrder_iff_cut",
                "Positional bit order holds exactly when a cut at or before the word length makes both blocks "
                + "increasing and the bits mark the values of the first block by zero and those of the second by one.",
                DescribeRole.Theorem),
            Node("unique-color", "Unique positional bits for nonidentity words in initial-zero decoding",
                "pOrder_color_unique",
                "If two bit functions put the same nonidentity word in positional bit order, they agree on every "
                + "label. Both must use the cut at the unique descent. This includes the positional decoder's "
                + "bit functions with initial zero.", DescribeRole.Theorem),
            Node("position-equiv", "Positional decoding bijection", "positionSideEquiv",
                "Crossing bit functions whose bit at label zero is zero correspond bijectively to nonidentity "
                + "permutation words starting at zero with two increasing position blocks. The reverse map reads "
                + "each label's block at the descent.", DescribeRole.Definition),
            Node("position-order", "Bit order of the positional decoder", "pOrder_positionSideEquiv",
                "For every input of the positional bijection, the output word lists the labels in the input's "
                + "positional bit order.", DescribeRole.Theorem),
            Node("position-cutoffs", "Successor cutoffs in positional bits", "pOrder_successor_cutoffs",
                "Take a word in positional bit order with bit zero at label zero. Its cyclic successor permutation "
                + "avoids decreasing triples exactly when there is no long internal run and the bits do not both "
                + "cross and end in one. It avoids decreasing quadruples exactly when a long internal run and a "
                + "final one do not occur together. A long internal run has at least two equal bits flanked on "
                + "both sides by the opposite bit.", DescribeRole.Theorem),
            Node("inverse-blocks", "Inversion exchanges the two decompositions",
                "shufflesIncreasingValueIntervals_iff_symm_positionBlocks",
                "A permutation word shuffles two increasing value intervals exactly when its inverse is increasing "
                + "on two position blocks.", DescribeRole.Theorem),
            Node("value-equiv", "Value-interval decoding bijection", "valueSideEquiv",
                "Inverting the positional decoder gives a bijection from crossing bit functions starting with zero "
                + "to nonidentity permutation words starting at zero that shuffle two increasing value intervals. "
                + "The input bit at each position records the interval of its output value.", DescribeRole.Definition),
            Node("value-inverse-order", "Bit order of the inverse value word", "pOrder_symm_valueSideEquiv",
                "The inverse of the value-decoded word puts the input bits in positional bit order. This makes "
                + "each bit of the original input readable from the value interval at its position.", DescribeRole.Theorem)
        ), []));

    private static DocumentBlock Node(string id, string title, string declaration, string prose, DescribeRole role) =>
        Describe.Lean(DescribeId.Create("archer-binary-side-" + id), DeclarationHandle.Create(Prefix + declaration),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), role);
}
