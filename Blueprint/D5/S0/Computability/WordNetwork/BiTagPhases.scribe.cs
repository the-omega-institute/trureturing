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
            Result("concatenate-moves", "afterMoves_add", "Join two continuing paths",
                "The exact move evaluator composes two successful continuing paths by adding "
                + "their lengths. An induction on the first length uses the literal table step."),
            Result("run-after-moves", "run_after_moves", "Use continuing moves as a run prefix",
                "After the counted continuing moves, the remaining fuel yields the later observation."),
            Result("no-halt-before-boundary", "run_none_before", "No halt in a continuing prefix",
                "A counted continuing path rules out a halt at any earlier fuel. An earlier halt "
                + "would persist at the full length by the run monotonicity theorem."),
            Result("index-left", "index_left", "Index left through marked bits",
                "Each green bit at the head enters the written zero run as the machine scans left."),
            Result("index-right", "index_right", "Restore the green run on the return scan",
                "In the return state each zero is changed to green before the head proceeds right."),
            Result("index-divider", "index_one_divider", "Index a single production divider",
                "One zero is consumed, the divider is changed to blank and the traversed run is "
                + "restored. The exact count includes both directions, the turn and the return."),
            Result("restore-pairs", "restore_pairs", "Restore successive pairs of bits",
                "Two zero bits take the alternating states back to the start of the restoration pair."),
            Result("restore-delimiter", "restore_delimiter", "Return to the indexing state",
                "The odd final block puts the delimiter under the second restoration state, "
                + "which marks it and returns to the first indexing state."),
            Result("restore-production", "restore_production_prefix",
                "Restore a sequence of even production blocks",
                "Each even block preserves restoration parity across its delimiter. The odd "
                + "block at the end changes parity and returns control to the dataword."),
            Result("print-left-prefix", "print_left_prefix", "Scan and mark the printing prefix",
                "The third state returns left over a contiguous block of green bits and temporary "
                + "blanks, stopping at a separately given boundary symbol."),
            Result("special-letter-length", "special_letter_lt_terminal",
                "Distinguish a special letter from the terminal marker",
                "The upper bound on the letter index separates the two lengths even though "
                + "they have the same digit residue.")))));
}
