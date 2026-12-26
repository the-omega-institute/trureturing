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
            Result("same-path-with-blanks", "afterMoves_equivalent", "Preserve the path under blank padding",
                "Equivalent tapes agree at every offset. Reading, writing and moving preserve this "
                + "agreement, so the same number of continuing steps reaches equivalent configurations."),
            Result("index-left", "index_left", "Index left through marked bits",
                "Each green bit at the head enters the written zero run as the machine scans left."),
            Result("index-right", "index_right", "Restore the green run on the return scan",
                "In the return state each zero is changed to green before the head proceeds right."),
            Result("index-divider", "index_one_divider", "Index a single production divider",
                "One zero is consumed, the divider is changed to blank and the traversed run is "
                + "restored. The exact count includes both directions, the turn and the return."),
            Result("index-next-divider", "index_next_divider", "Search past used dividers",
                "The same leftward search crosses used blank dividers, temporarily marking them "
                + "as separators. The return restores those markers and advances over one input bit."),
            Result("index-production-prefix", "index_production_prefix",
                "Index a finite prefix of production dividers",
                "Repeated searches consume exactly one input bit per divider and preserve the "
                + "remaining tape. Green blocks between consecutive dividers may have length zero."),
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
            Result("halt-print-prefix", "halt_after_print_prefix", "Halt at the left sentinel",
                "A left printing scan reaching the sentinel puts the head on its blank in state u6 "
                + "after two moves. The next tick halts and the full rewritten right side is retained."),
            Result("initial-synchronization", "load_synchronized", "Initialize the synchronized layout",
                "The original loader starts with the fixed production text and the chosen even "
                + "spacer. All initially loaded letters have the ordinary block encoding."),
            Result("terminal-divider-count", "load_terminal_divider_count", "Count the terminal indexing dividers",
                "The two letter sections contribute eight dividers per letter plus one per section. "
                + "The action section contributes eight per production plus one. The two sentinel "
                + "dividers complete the length of the terminal zero run when the action section is nonempty."),
            Result("right-scan-writes-two", "right_scan_writes_two", "Begin printing at the far end",
                "The rightward scan marks zeros and separators as it crosses the suffix. It then "
                + "writes two cells and returns to the new green cell in state u3."),
            Result("right-scan-writes-separator", "right_scan_writes_separator",
                "Append a separator and a zero",
                "The parallel scanner makes the same marks from state u4, then writes a separator "
                + "followed by a zero. The head then scans the previous cell in state u3."),
            Result("print-marker-select", "print_marker_select", "Select the scanner from the marker",
                "Four local transitions at the printing marker choose one of the two scanners. "
                + "The selectors distinguish the zero and green cells immediately beyond the "
                + "two other green cells."),
            Result("print-zero-pair-cycle", "print_zero_pair_cycle", "Return after appending a zero pair",
                "The leftward marker read starts a rightward scan, adds two zeros, marks the "
                + "selected production cells as processed and restores the original delimited "
                + "data region on its leftward return."),
            Result("print-separator-cycle", "print_separator_cycle", "Return after appending a separator",
                "The second printing branch appends a separator followed by a zero. The return "
                + "preserves the full old data region and stops at the green marker on its left."),
            Result("terminal-print-return", "terminal_print_return", "Preserve the delimited terminal region",
                "When the rightward pass starts just to the right of the left sentinel, the "
                + "return scan restores every marked bit and delimiter. The resulting tape "
                + "contains the entire data region between the sentinel and the two new bits."),
            Result("terminal-print-marks", "terminal_print_through_marks", "Restore the marked production region",
                "The right print pass reaches an explicit or implicit terminal blank. Its return "
                + "restores the data suffix and crosses each marked production cell up to the left sentinel."),
            Result("terminal-index-and-halt", "terminal_index_then_halt", "Index every divider and reach the halt",
                "Decompose the production text into green runs at divider boundaries. The counted searches "
                + "consume the terminal zero run, then the two printing scans give a true halt and preserve "
                + "the entire encoded suffix in order."),
            Result("terminal-frame-spacer", "terminal_frame_for_spacer", "Recover the two terminal delimiters",
                "The three consecutive dividers after the original spacer produce two separators "
                + "before a positive marker. Its length is the number of indexed dividers plus the "
                + "number of spacer cells."),
            Result("loaded-terminal-halt", "loaded_terminal_halts", "Halt from a loaded terminal tag at the head",
                "When the original loader starts on the last tag in a system with at least two tags, "
                + "the divider count and the terminal path apply to the actual loaded tape. The final tape "
                + "has the two separators, the exact positive marker, every suffix letter and the three final zeros."),
            Result("special-letter-length", "special_letter_lt_terminal",
                "Distinguish a special letter from the terminal marker",
                "The upper bound on the letter index separates the two lengths even though "
                + "they have the same digit residue."))));
}
