using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKCheckMachineDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKCheckMachine";

    private static DocumentBlock Result(string id, string declaration, string title, string text) =>
        Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A fixed stack controller reads the annotated SK bit stream and emits the original result code.",
        H("The finite annotated SK checker"),
        Blocks(
            Result("ordinary-size", "checker_ordinary_size", "Counting the actual instruction tables",
                "The assembled stack graph has 315 labels. The ordinary single-tape compiler allocates 18,605 states, including initialization."),
            Result("checker-malformed", "checker_malformed", "Malformed bits give the original malformed code",
                "Syntax preflight preserves the bits and checks the full frame before typing. An invalid input stops with decision false and the two-bit malformed code."),
            Result("checker-total", "checker_total", "Every input gives the canonical typed SK result",
                "Valid syntax is consumed in postfix order. The context and original annotations determine the output. The same instruction table terminates on every raw input with a quadratic stack-instruction bound in the input length."))));
}
