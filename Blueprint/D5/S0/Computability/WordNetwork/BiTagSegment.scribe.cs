using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagSegmentDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/WordNetwork/BiTagSegment.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Rows of the fixed six-state table replay against the complete word tape.",
        H("Finite runs of the six-state word tape"),
        Blocks(
            Theorem("rowTick_iff", "Checking one row against the current scan",
                "A row records the original state, scanned word, next state and operation. "
                + "The fixed table supplies both instruction words. Validating the four "
                + "fields and decoding the two instruction words gives exactly the local tick."),
            Theorem("replay_prefix", "A moving prefix follows the tape transitions",
                "Each row of a prefix advances the head once according to its instruction. "
                + "The result includes the entire left and right lists and the new state."),
            Theorem("replay_first_halt", "The last row gives the first halt",
                "The fuel equal to the number of rows returns the decision and the complete "
                + "tape. One less fuel yields no result."),
            Theorem("replay_append", "Joining two finite segments",
                "A moving segment hands the complete final configuration to the following "
                + "segment. A terminating segment admits only an empty continuation."),
            Theorem("replay_of_prefix", "Rows for an actual moving prefix",
                "Every fixed finite sequence of successful transitions yields exactly one "
                + "row per transition and recovers its final configuration."),
            Theorem("replay_of_first_halt", "Rows for an actual first halt",
                "A run that first halts at the given fuel yields a terminal segment of that "
                + "length, with the same decision and full tape."),
            Paragraph(Text("Identical rows can leave different tapes. With an empty right list, "
                + "state zero scans blank, writes a separator at "
                + "the scanned position and moves left. An empty left "
                + "list and a left list with a single bit give different new right lists.")))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
