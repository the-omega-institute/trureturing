using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagPhaseIndexPrintDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S0/Computability/WordNetwork/BiTagPhaseIndexPrint";

    private static DocumentBlock Result(string id, string name, string title, string proof) =>
        Describe.Lean(DescribeId.Create(id), DeclarationHandle.Create($"{Module}.{name}"),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(proof))), DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Indexing, restoring and printing on the literal six-state bi-tag table.",
        H("Production indexing, restoration and printing"),
        Blocks(
            Result("index-production-prefix", "index_production_prefix", "Consume one zero at each indexed divider",
                "For scannable used cells and green rows, the counted index pass marks the covered production prefix and leaves the unconsumed right suffix."),
            Result("restore-production-prefix", "restore_production_prefix", "Restore the even print prefix",
                "The restoring pass turns the encoded zero rows back to green, rebuilds the left prefix and leaves the right suffix in state one."),
            Result("letter-rule-dividers", "aRule_dividers", "Count the dividers of a letter rule",
                "Every letter-rule row has six separators, independent of the length of its green run."),
            Result("action-rule-dividers", "actionRule_dividers", "Count the dividers of an action rule",
                "A one-letter or two-letter action rule has seven separators."),
            Result("nonempty-count", "nonempty_count", "Count the dividers of intercalated rows",
                "Take a nonempty list of rows, each with n separators, and a gap with k separators. Intercalating the gap between consecutive rows gives a separator count that, after adding k, equals the number of rows times (n + k)."),
            Result("sound-edge-append", "soundEdge_append", "Concatenate admissible print edges",
                "All symbols in the concatenation are zero bits or separators if both edges satisfy that condition."),
            Result("sound-edge-cons", "soundEdge_cons", "Extend an admissible print edge",
                "Prefixing an admissible edge by a zero bit or a separator preserves admissibility."),
            Result("sound-edge-zeros", "soundEdge_zeros", "Admit a row of zero bits at the print edge",
                "Every symbol in a repeated zero run is a zero bit."),
            Result("print-zero-pairs", "print_zero_pairs", "Print a counted run of zero pairs",
                "The table consumes three green symbols for each pair of zeros added at the right edge, preserving the intervening data."),
            Result("print-separated-run", "print_separated_run", "Print a counted run with a separator",
                "The selected print branch appends the given number of zero pairs followed by a separator and a zero, and restores the recorded left boundary."),
            Result("begin-selected-print", "begin_selected_print", "Enter the selected print branch",
                "The print entry changes the marked prefix to its reversed print encoding and appends the first two zeros while retaining the existing data."),
            Result("sound-edge-printed-marks", "soundEdge_printed_marks", "Admit the printed encoding of marks",
                "Every symbol produced by the mark-to-print map is a zero bit or separator."),
            Result("dividers-count-add", "dividers_count_add", "Count separators across concatenation",
                "The separator count on two concatenated tape words is the sum of their individual counts."),
            Result("green-count", "green_count", "Count no separators in a green row",
                "A word made entirely of green symbols has separator count zero."),
            Result("dividers-count", "dividers_count", "Count one delimiter per green row",
                "Each green row contributes the separator that follows it, in addition to the separators already present in the suffix."),
            Result("covered-scannable", "covered_scannable", "Keep the covered prefix scannable",
                "Indexing green rows extends a scannable used prefix with green symbols and blanks only."),
            Result("covered-layout", "covered_layout", "Expand the indexed production prefix",
                "The covered part has the leading green marks, the original used cells, a blank before each row and a final blank."),
            Result("even-blocks-join", "evenBlocks_join", "Concatenate even runs in print order",
                "Encoding a concatenation of runs is the same as encoding its first part over the encoded second part and tail."),
            Result("restored-left-join", "restoredLeft_join", "Concatenate runs in restoration order",
                "Restoring the first group and then the second restores exactly the concatenated list of runs."),
            Result("indexed-marks", "indexedMarks", "Identify the printed encoding of indexed green rows",
                "Each entry n in rows gives the half-length of a green row of 2n cells. The printed word starts with a separator. In reverse row order, each row contributes one zero per green cell followed by a separator. For s spacers and r rows, the remaining run has 2s + r + 1 zeros. A closing separator and the unchanged tail follow."),
            Result("restored-dividers", "restored_dividers", "Restore the literal green rows and their dividers",
                "Start with a separator before the left suffix and restore the row half-lengths in reverse order. The result begins with a separator. The rows follow in their original order, each with 2n green cells for its entry n and a trailing separator. The left suffix is unchanged."),
            Result("halt-from-dividers", "halt_from_dividers", "Read the complete halt after the final divider",
                "Start in state u1. From the head outward, the left tape contains used cells (green or blank), a separator, green rows each followed by a separator, the sentinel b, g, blank and the left suffix. The right tape begins with one b per row plus one more b, then a separator and data consisting only of b and separators. The table halts with result true and leaves only the suffix on the left. On the right it leaves a blank, two b symbols, the printed marks, the data and two final b symbols. To print the marks, prepend a blank to the covered prefix, reverse the list and map blanks to separators and green cells to b."))));
}
