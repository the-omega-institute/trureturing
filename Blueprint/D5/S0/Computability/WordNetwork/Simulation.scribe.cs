using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class SimulationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/WordNetwork/Simulation.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Encoding the four symbols and finite control of a tape machine gives an exact local simulation.",
        H("Simulation of a tape machine by a growing word network"),
        Blocks(
            Theorem("decode_encode_tape", "Full tape readout",
                "The decoder recovers the two head-relative lists exactly, including represented "
                + "blank symbols. Reading the full tape is an observation, separate from a tick."),
            Theorem("encode_config_valid", "Valid encoding",
                "Any finite source configuration of a machine with at most 4096 states has a "
                + "valid encoding, including one with stored data on both sides of the head."),
            Theorem("initial_encode", "Bit-input initialization",
                "Loading bits directly into the word network gives the encoding of the source "
                + "machine on the same bits."),
            Theorem("tick_encode", "Exact transition simulation",
                "One source instruction takes one network tick. A continuing instruction yields "
                + "the next encoded configuration. A halting instruction yields the same decision "
                + "and encoded tape."),
            Theorem("run_encode", "Bounded execution",
                "For every fuel budget, both executions either return the corresponding halt "
                + "observation or exhaust fuel. Network faults are unreachable from an encoded "
                + "source state."),
            Describe.Lean(
                DescribeId.Create("bi-tag-reference-table"),
                DeclarationHandle.Create(Prefix + "biTagReference"),
                H("Six-state reference"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "The table is from Section 3.4 of Four small universal Turing machines, by "
                    + "Neary and Woods. The missing entry is encoded as a halt. Application "
                    + "to bi-tag inputs requires their initial tape encoding and a separate "
                    + "readout of the resulting tape."))),
                DescribeRole.Definition),
            Theorem("load_scans_data", "Two-sided bi-tag loader",
                "The production code and spacer blocks are to the left of the head. The dataword "
                + "begins under the head in the starting state and the omitted cells on both "
                + "sides are blank. The scanned symbol is the code for b whether the dataword "
                + "starts with an A letter or an E tag."),
            Theorem("bi_tag_empty_output_at_halt", "Empty bit prefix at every reference halt",
                "Every halted run has returned true at a blank scanned cell. The default "
                + "bit-prefix observation is empty. For example, the final tapes with a "
                + "blank followed by bit zero and a blank followed by bit one give the same "
                + "bit prefix, even though the full tapes differ."))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create("word-network-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
