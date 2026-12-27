using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Rewriting;

internal sealed class TypedSKStackCompileDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Rewriting/TypedSKStackCompile";

    private static DocumentBlock Result(string id, string declaration, string title,
        string explanation) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The existing stack compiler's concrete state budget for a word-network checker.",
        H("State capacity of the compiled stack controller"),
        Blocks(
            Result("typed-sk-op-eq-of-compiled-eq", "op_eq_of_compiled_eq", "Finite operation encoding",
                "The finite-label operation encoding is injective."),
            Result("typed-sk-asprogram-run", "asProgram_run", "Run the literal stack table",
                "Reading the same table as a stack program preserves the bounded run from every register frame."),
            Result("target-state-count", "targetStateCount", "Count the complete finite table",
                "For Q source control labels and k additional registers, the compiler has "
                + "Q(3k + 38) + k + 13 target states. The count includes initialization, the "
                + "controller's finish labels and the padding from the product encodings. It is "
                + "a count of actual finite state indices in the compiled program."),
            Result("fits-state-word", "fitsStateWord", "Fit the word-network state domain",
                "A compiled controller fits the word-network state word exactly when its source "
                + "state and register counts satisfy this inequality. The calculation concerns "
                + "control. The tape may grow with the input."),
            Result("run-word-network", "run_word_network", "Transfer a successful stack execution",
                "The actual compiled word program halts with the same decision, and its decoded "
                + "tape has the original output register as its bit prefix. The stack compiler "
                + "bounds the target time. Each logical target tick adds at most two explicit "
                + "tape words, giving a bound from the input length and the target time."),
            Result("syntax-frame-total", "syntaxFrameMachine_total",
                "Bound the time of the framing pass",
                "Each continuing instruction consumes an input bit or decreases a fixed rank of its control label. "
                + "The rank is at most fourteen. Sixteen times the remaining bit count plus the rank "
                + "decreases at every continuing instruction. Its initial value is sixteen times "
                + "the input bit count plus six, so sixteen times that count plus eight suffices."))));
}
