using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagPhasesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Computability/WordNetwork/BiTagPhases";

    private static DocumentBlock Result(string id, string name, string title, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{name}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Count marked-symbol indexing and parity-based restoration for the literal six-state bi-tag table.",
        H("Counted phases of the six-state bi-tag machine"),
        Blocks(
            Result("run-after-moves", "run_after_moves", "Use continuing moves as a run prefix",
                "After the counted continuing moves, the remaining fuel yields the later observation."),
            Result("initial-synchronization", "load_synchronized", "Initialize the synchronized layout",
                "The original loader starts with the fixed production text and the chosen even "
                + "spacer. All initially loaded letters have the ordinary block encoding."),
            Result("nonterminal-tag-step", "nonterminal_tag_step",
                "Take the source production at a leading nonterminal tag",
                "Each indexing pass consumes one zero and marks one production divider. The return "
                + "restores the intervening cells, including previously used dividers. The combined "
                + "tag and letter run selects the actual table row. The printing branches append "
                + "zero pairs or a separator and a zero, and preserve the earlier data on return. "
                + "The second letter of a two-letter row uses an extended block shorter than the "
                + "terminal marker. A terminal output tag uses a separated field. Other output "
                + "tags use an unbroken run. The complete path restores synchronization after a "
                + "positive number of moves and excludes an earlier halt."),
            Result("synchronized-rotation", "synchronized_rotation",
                "Rotate the first letter of any admitted synchronized prefix",
                "The ordinary encoding selects a row in the near letter section. The extended "
                + "encoding crosses the nonempty action section to select the corresponding far "
                + "row. Both rows write the same ordinary letter at the right edge. The even "
                + "runs restore the production text, and the odd run brings the head back to "
                + "the data boundary with the new even spacer."),
            Result("synchronized-terminal-halt", "synchronized_terminal_halts",
                "Halt with a terminal tag at a later synchronization point",
                "The terminal indexing passes consume the zeros that span the production dividers. "
                + "The rightward print pass reaches an explicit or implicit blank, then the return "
                + "restores the data and halts on the left sentinel in state six. The two separators "
                + "precede a positive marker whose length includes the current spacer. Agreement "
                + "at every tape offset preserves the true halt on the actual tape, with every suffix "
                + "letter in order, three final zeros and optional exterior blanks."))));
}
