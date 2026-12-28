using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagSourceAdapterDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/WordNetwork/BiTagSourceAdapter.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The actual bi-tag step realizes clockwise execution on inputs admitted by the loader.",
        H("The concrete bi-tag source and its clockwise rules"),
        Blocks(
            Paragraph(Text("The encoded input stores the finite production table itself and the nonempty head-relative word of a clockwise configuration. A working tag refers to its table row. The terminal rule uses the final tag.")),
            Theorem("source_rules", "The actual source step realizes the table rules",
                "For every numbered clockwise table, the actual bi-tag source step satisfies its "
                + "rotation, production and terminal rules. A working tag selects the table row, "
                + "whereas the terminal tag yields the complete terminal word."),
            Theorem("admitted_input", "The initial clockwise word has a valid source loading",
                "For any configuration and finite table, the translation has at least two tags, a "
                + "nonempty word after the tag, and a successful initial load equal to the tape loader. "
                + "Decoding the right tape of that load gives an empty prefix, the original current "
                + "state and the original head-relative ring."))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create("bitagsourceadapter-" + name.Replace('_', '-').Replace('.', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
