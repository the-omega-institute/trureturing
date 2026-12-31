using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagCompressedTapeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/WordNetwork/BiTagCompressedTape.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite tape stored in nonempty repeated runs has the same complete execution.",
        H("Exact repeated runs for the bi-tag tape"),
        Blocks(
            Paragraph(Text("A run records one word and the number of repetitions after its first "
                + "cell. An explicit run of blank cells retains its length. An empty side has no "
                + "first cell and supplies blank only when the machine reads beyond the represented tape.")),
            Theorem("expand_tick", "Expanding one transition",
                "The current state and nearest scanned word select the original instruction. "
                + "A write or move changes the heads of the two lists. Expanding the resulting runs "
                + "gives the exact successor, complete halted tape, or fault from the original transition."),
            Theorem("expand_run", "Agreement at every finite fuel budget",
                "Induction on fuel preserves both complete sides, with the same first halt decision, "
                + "fault, or exhaustion for any program and initial tape."),
            Theorem("expand_load", "Recovering the original initial configuration",
                "The one-letter and two-letter production layouts and the data frames are built "
                + "directly as repeated runs. Reversing the order of runs reverses the left list "
                + "exactly because every run consists of equal cells. Expansion preserves every "
                + "separator, explicit blank, state, and tape cell of the original loader."),
            Paragraph(Text("The representation avoids expanding a long run while advancing its head. "
                + "Constructing this initial tape enumerates the finite production blocks as runs. "
                + "The number of runs and the number of represented cells measure different costs.")))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create(name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
