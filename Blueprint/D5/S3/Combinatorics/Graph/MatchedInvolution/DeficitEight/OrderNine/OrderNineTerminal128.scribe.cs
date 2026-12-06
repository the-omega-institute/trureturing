using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine;

internal sealed class OrderNineTerminal128Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/OrderNineTerminal128.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The batch represents exactly the eligible graph isomorphism classes of its input.",
        H("Order nine terminal128"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-ordernineterminal128-terminal9-128-usable"),
                DeclarationHandle.Create(Prefix + "terminal9_128_usable"),
                H("Terminal9 128 usable"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every graph on this vertex set, representation by the selected batch is equivalent to eligibility at deficit eight and representation by the input batch. The proof checks the individual input rows and transports eligibility across actual graph isomorphisms."))), DescribeRole.Theorem)),
        []));
}
