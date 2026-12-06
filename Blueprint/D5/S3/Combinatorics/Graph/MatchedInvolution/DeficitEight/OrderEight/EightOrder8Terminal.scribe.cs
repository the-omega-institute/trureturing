using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight;

internal sealed class EightOrder8TerminalDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The checked terminal filter selects precisely the usable connected representatives in the indicated batch.",
        H("Eight order8terminal"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8terminal-selected8-eq"),
                DeclarationHandle.Create(Prefix + "selected8_eq"),
                H("Selected8 eq"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Filtering the representatives at edge count 8 by the deficit-eight usable-type predicate yields exactly the listed selected representatives."))), DescribeRole.Theorem)),
        []));
}
