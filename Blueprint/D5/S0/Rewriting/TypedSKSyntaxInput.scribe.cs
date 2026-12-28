using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKSyntaxInputDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKSyntaxInput";

    private static DocumentBlock Result(string id, string declaration, string title, string text) =>
        Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The finite framing pass recognizes the annotated SK codec and preserves the original input for checking.",
        H("Syntax preflight"),
        Blocks(
            Result("framing-encoding", "framing_accepts_encoding", "Every encoded syntax tree is accepted",
                "The framing machine accepts the complete context and term encoding in finite fuel, with both framing registers empty."),
            Result("framing-unary-header", "framing_accepts_unary_header", "An accepting unary header has a terminator",
                "An accepting run from an atom or variable header has consumed a unary name followed by zero. The remaining run accepts with the corresponding completed frame, and the consumed fuel is the name plus six."),
            Result("framing-packet", "framing_accepts_packet", "An accepting nonempty prefix contains a packet",
                "Acceptance implies that the pending input is empty or begins with one complete token packet, including its required unary terminator where applicable."),
            Result("framing-exact", "framing_accepts_iff_decode", "Acceptance is equivalent to codec success",
                "The physical framing machine accepts within some finite fuel exactly when the original codec decodes the complete input to a context and term."),
            Result("framing-malformed", "framing_rejects_malformed", "A malformed input reaches a rejecting halt",
                "If the decoder returns none, the framing run with sixteen times the input bit length plus eight fuel halts with decision false."),
            Result("preflight-run", "preflight_run", "Every input reaches its exact preflight decision",
                "Within twenty-one times the input bit length plus fourteen stack instructions, preflight halts with the complete input in register zero and accepts exactly when the codec decodes it."),
            Result("preflight-clears", "preflight_accepts_and_clears", "A valid encoding is ready for the checker",
                "A complete encoding reaches an accepting halt within the same bound, preserving the original input and clearing the two grammar registers."),
            Result("preflight-word-halt", "preflight_word_halt", "The ordinary word-network execution preserves the grammar decision",
                "The ordinary compiled controller uses 2171 states including initialization. The word-network run halts within the compiler budget, retains the input on the decoded tape, has encoded tape size at most the input length plus twice the number of steps, and accepts exactly on decoder success."))));
}
