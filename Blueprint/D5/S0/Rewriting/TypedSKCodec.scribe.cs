using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKCodecDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKCodec";

    private static DocumentBlock Result(string id, string declaration, string title,
        string explanation) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Binary framing and stack checking for annotated SK",
        H("Binary framing and stack checking for annotated SK"),
        Blocks(
            Paragraph(Text("Each postfix token begins with three bits. A natural name or index "
                + "uses a run of ones followed by a zero, so an index can exceed one machine word. "
                + "The decoder requires exactly a context and a term on its final syntax stack.")),
            Result("input-roundtrip", "decodeInput_encodeInput", "Read back the entire input",
                "For every finite context and annotated term, reading the encoding returns the "
                + "original context and term. The input carries syntax, including all type annotations."),
            Result("syntax-token-step", "build_sound", "Account for one consumed token",
                "A successful syntax-stack step adds exactly the consumed token to the "
                + "stack serialization, in bottom-to-top order. The physical framing proof "
                + "uses this same constructor step and serialization."),
            Result("canonical-input", "decodeInput_exact", "A successful parse consumes the encoding",
                "Whenever the parser returns a context and term, the whole input equals the "
                + "encoding of those two objects. The token scan and the syntax stack both "
                + "preserve the input prefix that has been consumed."),
            Result("stack-check", "check_eq_infer", "Check a term with a stack",
                "The instruction list checks variable positions, pushes the declared combinator "
                + "types and compares the argument type with the function domain. Execution consumes "
                + "one instruction at each stage and has the same result as recursive inference."),
            Result("input-check", "checkInput_encodeInput", "Check an encoded term",
                "On every encoded context and term, the checker returns the inferred type or "
                + "rejects the term. The encoded closed identity at the first atomic type "
                + "evaluates to an accepted arrow type. The checker theorem and the equivalence "
                + "with declarative typing give the corresponding typing judgment."),
            Result("result-roundtrip", "decodeResult_encodeResult", "Read back the result",
                "The result codec has distinct representations for malformed syntax, rejected "
                + "terms and a type payload. The result decoder only parses the payload."),
            Result("canonical-result", "decodeResult_exact", "Successful result parsing is exact",
                "Returning a result requires the complete matching status code and payload."))));
}
