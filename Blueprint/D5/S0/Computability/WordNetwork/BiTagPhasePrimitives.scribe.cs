using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagPhasePrimitivesDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Computability/WordNetwork/BiTagPhasePrimitives";

    private static DocumentBlock Result(string id, string name, string title, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{name}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Counted moves and synchronization for the six-state bi-tag machine.",
        H("Continuing moves and initial synchronization"),
        Blocks(
            Result("run-after-moves", "run_after_moves", "Use continuing moves as a run prefix",
                "After the counted continuing moves, the remaining fuel yields the later observation."),
            Result("initial-synchronization", "load_synchronized", "Initialize the synchronized layout",
                "The original loader starts with the fixed production text and the chosen even "
                + "spacer. All initially loaded letters have the ordinary block encoding."),
            Result("after-moves-add", "afterMoves_add", "Join two successful continuing paths",
                "If each counted path ends at the start of the next, their sum reaches the same final configuration."),
            Result("run-none-before", "run_none_before", "Exclude a halt within a continuing prefix",
                "At any fuel at most the length of a successful continuing prefix, the reference run returns no halt."),
            Result("after-moves-equivalent", "afterMoves_equivalent", "Replay a continuing path on an equivalent tape",
                "Agreement of the state and all tape offsets yields an equivalent endpoint after the same number of moves."))));
}
