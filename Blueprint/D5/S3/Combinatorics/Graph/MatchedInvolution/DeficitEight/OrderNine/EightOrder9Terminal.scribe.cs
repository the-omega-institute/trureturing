using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderNine;

internal sealed class EightOrder9TerminalDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderNine/EightOrder9Terminal.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The batch represents exactly the eligible graph isomorphism classes of its input.",
        H("Eight order9terminal"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightorder9terminal-selected8-covers"),
                DeclarationHandle.Create(Prefix + "selected8_covers"),
                H("Selected8 coverage"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every graph of this order, the selected list represents precisely the eligible isomorphism classes represented by the terminal level, by composition of the batch coverage proofs."))), DescribeRole.Theorem)),
        []));
}
