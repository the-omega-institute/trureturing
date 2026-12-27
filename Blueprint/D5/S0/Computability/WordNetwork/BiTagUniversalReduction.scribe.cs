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
            Paragraph(Text("The original numerical code and its argument fix the input. The "
                + "explicit bounded interpreter and its finite production table are the same for all queries.")),
            Result("translate-admitted", "translate_admitted", "The translated input is admitted",
                "There are at least two tags and a nonempty word. The initial right tape decodes to the original tag and ring."),
            Result("source-value", "source_value_iff", "The actual source returns exactly the original value",
                "The output comes from the inclusive right side of the halted tape. Each partial result has a terminating source run, and every decoded numerical result is a partial result."),
            Result("source-terminates", "source_terminates_iff", "Termination in either model",
                "A numerical query has a defined value exactly when the actual source exposes a complete terminating tape."),
            Result("source-terminal-word", "source_halt_yields_value", "Every raw terminal word has a numerical result",
                "The original execution produces a numbered native stopping tape. Its inclusive right side carries the independently established partial result."),
            Result("source-budget", "source_budget", "Counted execution gives a source budget",
                "The bound is computed from the explicit starting tape length and the counted native instructions, including the final source observation."),
            Result("source-value-budget", "source_value_within_budget", "A bounded replay for every produced value",
                "A terminating original calculation has a counted native trace, a finite source budget and the exact decoder result. The displayed bounds concern the bi-tag source transitions."))));
}
