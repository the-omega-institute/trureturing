using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Algebra.AffineWalsh;

internal sealed class CircuitTickDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Algebra/AffineWalsh/CircuitTick";

    private static DocumentBlock Result(string id, string declaration, string title,
        string explanation) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{declaration}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(explanation))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The fixed two-word controller preserves all six-state ticks and bounded runs.",
        H("The six-state circuit drives the word network"),
        Blocks(
            Result("circuit-tick", "circuitTick_eq_tick", "The same tick on every configuration",
                "Test the state before the scanned symbol. On valid inputs the fixed two-word "
                + "controller returns the serialized reference instruction. Decoding those two words "
                + "selects the same movement, clean halt, or next state. The original tape update "
                + "and observation specify the complete tape, including a cell that will only be "
                + "checked when next scanned."),
            Result("circuit-run", "circuitRun_eq_run", "The same result for every fuel budget",
                "With zero fuel both runs return no observation. Otherwise each pair of ticks "
                + "agrees. A next state reduces the remaining fuel by one and the two runs "
                + "continue on the same tape. A halt returns the full tape and a fault returns "
                + "the original error. The same argument transfers prior reference-machine "
                + "simulation and the empty-production failure case."))));
}
