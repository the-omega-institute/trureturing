using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagUniversalReductionDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Computability/WordNetwork/BiTagUniversalReduction";

    private static DocumentBlock Result(string id, string declaration, string title, string text) =>
        Describe.Lean(
            DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(text))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "One fixed effective bi-tag source preserves the exact output of the numerical universal interpreter.",
        H("An effective reduction to the admitted bi-tag source"),
        Blocks(
            Paragraph(Text("The original numerical code and its argument fix the input. "
                + "The executable bounded interpreter and finite production table are fixed. "
                + "The translation is the clockwise encoding of that table and the numbered initial ring. "
                + "Apply the source adapter's admitted-input result to these exact operands. "
                + "There are at least two tags and a nonempty list of letters after the tag. "
                + "The restricted loader returns exactly the configuration returned by the original loader. "
                + "Its initial right tape decodes to an empty before-tag list, the initial ring's tag, "
                + "and all its letters in order.")),
            Result("source-value", "source_value_iff", "The actual source returns exactly the original value",
                "For every program, argument and number, the number is a partial result exactly when "
                + "there is a source fuel budget and a returned tape that decodes to that number. "
                + "The decoder reads the inclusive right side of the halted tape."),
            Result("source-terminates", "source_terminates_iff", "Termination in either model",
                "For every program and argument, the partial result is defined exactly when the "
                + "actual source execution returns a complete tape at some fuel budget."),
            Result("source-terminal-word", "source_halt_yields_value", "Every raw terminal word has a numerical result",
                "Fix a program, argument, fuel and raw terminal word returned at that fuel. "
                + "At the same fuel, executing and decoding the source observation returns a complete tape, "
                + "and the inclusive right side of this tape decodes to a number."),
            Result("source-budget", "source_budget", "Counted execution gives a source budget",
                "Given a numbered native halt after steps moves and writes, let cells count the left list, "
                + "head and right list of the initial numbered tape. Set turns to "
                + "steps * (2 * (cells + steps + 2) + 1) + 1. There is a bi-tag fuel budget at most "
                + "turns * (cells + turns + 4) + 1 for which the source returns exactly the native output tape."),
            Result("source-value-budget", "source_value_within_budget", "A bounded replay for every produced value",
                "For every number returned by the original partial program, there are a counted native halt, "
                + "a tape and a source fuel budget. With cells and turns as above for that counted halt, "
                + "the source fuel is at most turns * (cells + turns + 4) + 1. Both runs return that tape, "
                + "whose numerical readout is the given result.")),
        [DocumentEdge.Dependency.Create(GidRef.Create("D5/S0/Computability/WordNetwork/BiTagSourceAdapter"))]));
}
