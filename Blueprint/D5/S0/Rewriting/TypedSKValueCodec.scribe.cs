using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKValueCodecDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKValueCodec";

    private static DocumentBlock Result(string id, string declaration, string title,
        string explanation) => Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Length and value frames for raw bits, fuel and complete run results",
        H("Length and value frames for raw bits, fuel and complete run results"),
        Blocks(
            Paragraph(Text("The first bit is least significant. A word of length n is represented "
                + "by the pair of n and its binary value. The partial inverse checks that the value "
                + "is smaller than two to the power n and reads exactly n bits.")),
            Result("bit-frame", "bitDecode_exact", "Read back a bit frame",
                "For every number and bitstring, decoding gives that bitstring exactly when "
                + "the number is its length and value code."),
            Result("input-frame", "unpackInput_exact", "Read back an input and fuel",
                "For every number and bitstring with a natural fuel, decoding gives that pair "
                + "exactly when the number is its input code. Zero fuel is included."),
            Result("run-frame", "unpackRun_exact", "Read back a complete run result",
                "For every number and run result, decoding gives that result exactly when "
                + "the number is its run code. Fuel exhaustion, state faults, symbol faults "
                + "and unreadable tapes have separate tags. Both decisions retain every payload bit."),
            Paragraph(Text("The decoder laws imply injectivity. Equal codes decode to equal bitstrings "
                + "or equal complete run results, including their decision and every payload bit.")),
            Paragraph(Text("For any bitstring b and natural fuel f, let w be its length, "
                + "v = bitsValue(b), and c = bitCode(b). Then v < 2^w, c < (max(w, v) + 1)^2, "
                + "and packInput((b, f)) < (max(c, f) + 1)^2. In WordArithmetic, "
                + "fixedBits_bitsValue and bitsValue_fixedBits give v = v mod 2^w. "
                + "Since 2^w is positive, Nat.mod_lt gives the first bound. The pinned Mathlib lemma "
                + "Nat.pair_lt_max_add_one_sq applied to (w, v) and (c, f) gives the other two.")),
            Result("input-primitive-recursive", "input_codec_primrec",
                "Pack and unpack inputs by primitive recursion",
                "Encoding folds over the raw bits. Decoding reads one digit per step for "
                + "the declared width, subject to the canonical value check."),
            Result("result-primitive-recursive", "packRunFrame_primrec",
                "Pack the numeric fields of a run result",
                "Pair the result tag with the length and value code of the returned word. "
                + "The pairing and the fold over the bits are primitive recursive."),
            Result("run-codec-primitive-recursive", "run_codec_primrec",
                "Pack and unpack complete run results by primitive recursion",
                "The source result is equivalent to a choice between four errors and a decision with "
                + "its full bitstring. Both directions use the same numeric frames. Decoding rejects "
                + "unknown tags, nonempty error payloads and noncanonical bit frames."))));
}
