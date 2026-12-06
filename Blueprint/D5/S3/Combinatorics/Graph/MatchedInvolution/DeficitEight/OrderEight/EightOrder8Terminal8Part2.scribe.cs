using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight;

internal sealed class EightOrder8Terminal8Part2Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part2.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The checked terminal filter selects precisely the usable connected representatives in the indicated batch.",
        H("Eight order8terminal8part2"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8terminal8part2-terminal8-48"),
                DeclarationHandle.Create(Prefix + "terminal8_48"),
                H("Terminal8 48"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Filtering this explicit batch of eight-edge representatives by the deficit-eight usability test yields the recorded selected list."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8terminal8part2-terminal8-56"),
                DeclarationHandle.Create(Prefix + "terminal8_56"),
                H("Terminal8 56"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Filtering this explicit batch of eight-edge representatives by the deficit-eight usability test yields the recorded selected list."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8terminal8part2-terminal8-64"),
                DeclarationHandle.Create(Prefix + "terminal8_64"),
                H("Terminal8 64"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Filtering this explicit batch of eight-edge representatives by the deficit-eight usability test yields the recorded selected list."))), DescribeRole.Theorem)),
        []));
}
