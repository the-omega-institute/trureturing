using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagTM0TapeDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/WordNetwork/BiTagTM0Tape.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite list tapes denote native TM0 tapes and respect loading and instructions.",
        H("Finite representatives of native tapes"),
        Blocks(
            Paragraph(Text("The ring simulation represents the head and both blank-extended sides "
                + "using finite lists with the nearest neighbors first. Moving into an empty side "
                + "supplies the default blank.")),
            Theorem("denote_load", "Loading agrees with the native tape",
                "For every inhabited tape alphabet and every input list, denoting the finite "
                + "tape loaded using the default blank gives the native tape initialized on that list."),
            Theorem("denote_act", "The finite tape respects every native instruction",
                "For every inhabited tape alphabet, finite tape and native instruction, denoting "
                + "the updated finite tape gives the result of performing that instruction on the "
                + "original native tape. This includes writing a symbol and moving in either "
                + "direction, including moving into a previously implicit blank."))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create("bitagtm0tape-" + name.Replace('_', '-').Replace('.', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
