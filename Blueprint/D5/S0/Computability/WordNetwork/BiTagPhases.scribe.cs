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
            Result("print-letter-row", "print_letter_row", "Print the selected ordinary-letter row",
                "For a letter of index a, the selected row contains 12a green cells in groups of three. "
                + "Each group appends two zeros. The last two green cells and the literal separator "
                + "append a separator and a zero. The theorem records the whole output region "
                + "at the next separator, before the restoration scan."),
            Result("print-separated-fields", "print_separated_fields", "Print consecutive production fields",
                "Read a list of separated green runs from right to left. Each run prints its "
                + "own zero pairs and separator, then preserves the marked region for the next run."),
            Result("print-nonterminal-fields", "print_nonterminal_fields", "Start restoration after a tag",
                "After the separated fields the unbroken tag run prints two zeros per triple. "
                + "The next divider starts restoration with the entire printed region on the right."),
            Result("selected-action-unbroken-tag", "selected_action_unbroken_tag",
                "Restore the full tape after a selected row with an unbroken tag",
                "Each printed field contributes an even marked run before the data and a separated "
                + "new run after it. Restore these marked fields in reverse order, then the indexed "
                + "prefix and spacer. The original data remains, followed by the appended fields "
                + "and the unbroken tag run. The premise specifies the selected row layout."),
            Result("action-row-selection", "action_row_selection",
                "Select the actual nonterminal production row",
                "Reading from the data end reverses the action rows into ascending tag and "
                + "letter order. All preceding rows contribute eight separators each, and the "
                + "near letter section and entry separators account for the remaining index."),
            Result("nonterminal-tag-step", "nonterminal_tag_step",
                "Take the source production at a leading nonterminal tag",
                "The combined tag and letter run selects exactly the actual table row. The "
                + "second letter of a two-letter row uses its extended block. A terminal output "
                + "tag uses a separated field. The other output tags use an unbroken run. The "
                + "complete instruction path restores synchronization after a positive number "
                + "of moves and excludes an earlier halt."),
            Result("indexed-letter-restore", "indexed_letter_begins_restore",
                "Read the appended letter at the start of restoration",
                "A finite divider prefix runs from indexing to the selected row. The right scan and "
                + "return keep the old data suffix, replace the old sentinel with the start of the "
                + "appended letter, and place the head at the production restoration boundary."),
            Result("rotate-selected-letter", "rotate_selected_letter",
                "Restore the synchronized shape after an ordinary-letter rotation",
                "Even indexed runs restore their green cells and dividers in order. The odd run "
                + "made from the spacer and the old letter ends at its delimiter. The machine then "
                + "returns to the first state with that letter appended and an even spacer."),
            Result("ordinary-letter-selection", "ordinary_letter_selection",
                "Locate an ordinary letter's production on the actual tape",
                "The nearest letter section is read in increasing letter order. Each prior "
                + "row contributes eight indexed dividers, in addition to the three at the "
                + "spacer boundary."),
            Result("ordinary-letter-step", "ordinary_letter_step",
                "Rotate one leading ordinary letter to the source tail",
                "The selected row restores the entire production region and moves the leading "
                + "letter to the tail. The remaining prefix may contain longer letter blocks. "
                + "The run stays in continuing transitions until the next synchronized boundary."),
            Result("extended-letter-selection", "extended_letter_selection",
                "Locate an extended letter in the far letter section",
                "After the first divider, the scan crosses the rest of the near letter section, "
                + "the entire nonempty action section and the rows preceding the letter in the far "
                + "section. All intervening green runs have even length."),
            Result("extended-letter-step", "extended_letter_step",
                "Rotate one leading extended letter to the source tail",
                "The far letter row writes the ordinary form of the same letter. The full tape "
                + "returns to a synchronized configuration after a positive number of continuing "
                + "moves, with no earlier halt."),
            Result("synchronized-rotation", "synchronized_rotation",
                "Rotate the first letter of any admitted synchronized prefix",
                "Decode the first represented pair and inspect its representation flag. The two "
                + "proved paths cover both encodings, with identical source rotation and continued "
                + "synchronization."),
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
            Result("synchronized-terminal-halt", "synchronized_terminal_halts",
                "Halt with a terminal tag at a later synchronization point",
                "Use the current even spacer in the canonical terminal run. Agreement at every "
                + "tape offset preserves both its finite halt and its decision. On the actual tape, "
                + "every cell after the last payload zero is an optional exterior blank."),
            Result("special-letter-length", "special_letter_lt_terminal",
                "Distinguish a special letter from the terminal marker",
                "The upper bound on the letter index separates the two lengths even though "
                + "they have the same digit residue."))));
}
