using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagPhaseTerminalDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Computability/WordNetwork/BiTagPhaseTerminal";

    private static DocumentBlock Result(string id, string name, string title, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{name}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The terminal tag reaches a true halt with the complete right tape.",
        H("Terminal-tag execution"),
        Blocks(
            Result("synchronized-terminal-halt", "synchronized_terminal_halts",
                "Halt with a terminal tag at a later synchronization point",
                "There are at least two tags. With the terminal tag at the head, the input's "
                + "letter lies in the suffix and witnesses a positive alphabet size. "
                + "The terminal indexing passes consume the zeros that span the production dividers. "
                + "The rightward print pass reaches an explicit or implicit blank, then the return "
                + "restores the data and halts on the left sentinel in state six. The two separators "
                + "precede a positive marker whose length includes the current spacer. Agreement "
                + "at every tape offset preserves the true halt on the actual tape, with every suffix "
                + "letter in order, three final zeros and optional exterior blanks."))));
}
