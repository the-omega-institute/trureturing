using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagIndexedRunsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/WordNetwork/BiTagIndexedRuns.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "A finite index range can supply one tape block without materializing the remaining blocks.",
        H("Indexed blocks of the bi-tag tape"),
        Blocks(
            Paragraph(Text("The cursor pairs explicit runs with an index into a finite block sequence. "
                + "When the explicit prefix is empty, it opens only the current block. "
                + "The index records the remaining sequence without allocating its blocks.")),
            Theorem("Cursor.expand_pop", "Consuming an indexed cell",
                "Reading and consuming the first cell returns the head and tail of the complete "
                + "expanded list. A represented blank is a cell and advances the cursor. "
                + "An exhausted cursor has no first cell."),
            Theorem("expand_rulePrefix", "The reversed prefix of the production list",
                "The final single-letter rule list becomes the first rule list after reversing "
                + "the production side. Its indexed representation begins with three separators "
                + "and generates the letter blocks in increasing order, keeping their intervening separators.")))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create(name.Replace('.', '-').Replace('_', '-')),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
