using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S0.Computability.WordNetwork;

internal sealed class BiTagIndexedRunsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S0/Computability/WordNetwork/BiTagIndexedRuns.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Indexed tape blocks preserve the complete bi-tag load and every finite word-network run.",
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
                + "and generates the letter blocks in increasing order, keeping their intervening separators."),
            Theorem("expand_load", "Both indexed initial lists",
                "On the left the spacers precede the reversed production blocks. The mixed "
                + "part uses quotient and remainder to select an original tag and letter. "
                + "On the right the two input letter lists surround the tag block. "
                + "The complete expansion gives the original initial state and both sides."),
            Theorem("expand_run", "Agreement at every finite fuel budget",
                "The same table selects each transition from the scanned cell. "
                + "Each move reads or writes only the required cells. A finite execution "
                + "therefore agrees after expansion on exhaustion, fault, and the decision and "
                + "complete tape at halt."))));

    private static DocumentBlock Theorem(string name, string title, string prose) =>
        Describe.Lean(
            DescribeId.Create(name.Replace('.', '-').Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Prefix + name), H(title), StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
