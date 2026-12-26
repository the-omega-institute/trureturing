using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class TapeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/WordNetwork/Tape.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A growing word tape can update its head locally and stays finite after each finite prefix.",
        H("Local updates on a growing word tape"),
        Blocks(
            Theorem("ofWords_toWords", "Two-word instruction encoding",
                "One word gives the next state, or zero at a halt. The other word encodes one "
                + "of twelve write/move choices or a halting decision. Decoding reverses this "
                + "encoding when the control state count fits in the state word."),
            Theorem("wordTable_read", "Reading a serialized table",
                "Decoding the two words at a given state and scanned-symbol index retrieves "
                + "the instruction used by the logical table. Four entries per state and two "
                + "words per entry give eight words per state in this encoding."),
            Theorem("initial_valid", "Finite input",
                "The input loader produces a valid configuration for the program. The initial "
                + "state is in range, every represented cell uses a valid symbol, and the tape "
                + "contains exactly one word per input bit. Unrepresented cells are blank."),
            Theorem("tick_valid", "One local update",
                "A valid configuration either halts with the same tape or produces a valid successor. "
                + "A successful transition never reduces the represented word count. It adds at most "
                + "one word from a nonempty tape, or two words from the empty tape. "
                + "A tick from a valid configuration cannot fault. "
                + "If a malformed word lies away from the head, a tick can move over valid "
                + "data without detecting it. It faults when that word is scanned."),
            Theorem("advances_valid", "Finite execution prefixes",
                "After n successful transitions from a valid configuration, the result is valid. "
                + "Its tape has at most the initial word count plus n, with an additional word "
                + "allowed if the tape starts empty and n is positive."))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create("growing-tape-" + name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
