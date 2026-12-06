using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine;

internal sealed class OrderNineTerminal208Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal208.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The checked terminal filter selects precisely the usable connected representatives in the indicated batch.",
        H("Order nine terminal208"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-ordernineterminal208-terminal9-208-usable"),
                DeclarationHandle.Create(Prefix + "terminal9_208_usable"),
                H("Terminal9 208 usable"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Filtering this explicit batch of eight-edge representatives by the deficit-eight usability test yields the recorded selected list."))), DescribeRole.Theorem)),
        []));
}
