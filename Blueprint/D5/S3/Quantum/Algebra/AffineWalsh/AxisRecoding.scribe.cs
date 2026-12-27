using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class AxisRecodingDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Quantum/Algebra/AffineWalsh/AxisRecoding.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Putting the two base-four digits on one axis permits local selection of a fixed ROM.",
        H("Same-axis recoding of the six-state controller"),
        Blocks(
            Theorem("decode_eq_some_iff", "Four-bit interface",
                "For each number from 0 through 15, put its low base-four digit in the shift "
                + "of axis zero and its high digit in the scale of the same axis. Decoding a "
                + "word yields that number exactly when the word is its encoding. The "
                + "interface rejects 16 and leaves the input symbol in its original code."),
            Theorem("codec_circuits", "Converters at the interface",
                "On every four-bit input the encoder gives its same-axis word and the decoder "
                + "restores the original word. Each converter uses one exchange of axes zero "
                + "and one, which is a different operation from swapping the two halves."),
            Theorem("codec_requires_exchange", "Standalone converter lower bounds",
                "For the encoder, original words 0 and 4 agree on axis zero, but their "
                + "encodings disagree there. For the decoder, their encodings agree on "
                + "axis one, but the original words disagree there. Axis locality excludes "
                + "each conversion without a cross-axis operation, even with XOR."),
            Theorem("lookup_correct", "Every instruction of the actual ROM",
                "The circuit takes the recoded state and the original symbol. It forms an "
                + "indicator for each row and accumulates each output digit independently. "
                + "All 24 complete pairs of output words are the encoded next state and "
                + "operation of the original table. In particular, state 5 and symbol 0 "
                + "give the recoded halt pair 0 and 193, which decodes to 0 and 13."),
            Paragraph(Text(
                "Measure the gate counts by following the calls in encodeWith, decodeWith "
                + "and coreWith. Count each composition, half swap and axis exchange once, "
                + "even if its result is reused. Inputs and fixed literals start at depth zero. "
                + "Each gate adds one to the maximum depth of its operands. For two outputs, "
                + "take the larger output depth.")),
            Paragraph(Text(
                "The encoder uses two masking compositions and pack for a total of four "
                + "compositions and three half swaps, with one axis exchange. The decoder uses "
                + "two lower calls, a separate half swap, liftShift and a final composition "
                + "for the same counts, including one axis exchange. Each schedule adds five to its "
                + "input depth. One exchange is minimal for each standalone conversion by "
                + "the lower bounds above.")),
            Paragraph(Text(
                "In the core, splitting the state costs two compositions and one half swap. "
                + "The ten indicators cost forty compositions and ten half swaps, and the two "
                + "high indicators each use an extra half swap. The six row flags and 24 cell "
                + "masks each use one composition and one half swap. Each of the 96 digit "
                + "updates uses three compositions and two half swaps. The two final packs "
                + "use four compositions and six half swaps in total. This gives 364 "
                + "compositions, 241 half swaps and zero axis exchanges.")),
            Paragraph(Text(
                "With state depth a and symbol depth b, each cell mask has depth "
                + "m = max(a + 12, b + 7). A digit update at depth d produces depth "
                + "max(d, m + 4) + 1. Starting at a literal, 24 updates give depth m + 28. "
                + "Each final pack adds four, giving depth 44 for the standalone core. "
                + "For the direct construction, put one encoder before the state input and "
                + "one decoder after each of the two core outputs. The core then ends at "
                + "depth 49 and the decoders end at depth 54. Adding the three converter "
                + "counts to the core gives 376 compositions, 250 half swaps and three "
                + "axis exchanges. This measures a direct construction and gives an "
                + "upper bound of three exchanges for the whole conversion and lookup.")))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create("axis-recoding-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
