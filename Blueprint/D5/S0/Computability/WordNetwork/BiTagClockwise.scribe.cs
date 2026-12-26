using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagClockwiseDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/WordNetwork/BiTagClockwise.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Clockwise instructions translate to bi-tag productions with an exact cost and terminal readout.",
        H("Clockwise machines and bi-tag execution"),
        Blocks(
            Theorem("macro_step", "The cost of one clockwise instruction",
                "The ring starts immediately after the current state tag. A mixed production writes "
                + "one or two letters followed by the next tag. Each letter ahead of that tag rotates "
                + "once, so the segment takes the old ring length plus the number of written letters. "
                + "The tag then precedes the updated ring at the next head position. This is the "
                + "translation of Neary and Woods, Four Small Universal Turing Machines, section 2.2, "
                + "with an exact number of steps for each instruction."),
            Theorem("run_encode", "Exact observation at every budget",
                "The source step implements the letter rotation, table production and terminal rules. "
                + "Charge one unit for each rotation and mixed production and one unit to read the "
                + "terminal tag. At every budget the clockwise run and the corresponding bi-tag run "
                + "agree on whether they have returned an observation. A returned bi-tag word is the "
                + "terminal state tag followed by the entire head-relative ring. The decoder reads "
                + "that word alone. The costs measured here are steps of the abstract bi-tag system."))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create("bitag-clockwise-" + name.Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
