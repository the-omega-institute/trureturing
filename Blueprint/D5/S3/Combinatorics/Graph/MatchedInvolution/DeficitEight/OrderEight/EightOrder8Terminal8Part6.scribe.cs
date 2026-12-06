using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderEight;

internal sealed class EightOrder8Terminal8Part6Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderEight/EightOrder8Terminal8Part6.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The checked terminal filter selects precisely the usable connected representatives in the indicated batch.",
        H("Eight order8terminal8part6"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8terminal8part6-terminal8-144"),
                DeclarationHandle.Create(Prefix + "terminal8_144"),
                H("Terminal8 144"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Filtering this explicit batch of eight-edge representatives by the deficit-eight usability test yields the recorded selected list."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8terminal8part6-terminal8-152"),
                DeclarationHandle.Create(Prefix + "terminal8_152"),
                H("Terminal8 152"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Filtering this explicit batch of eight-edge representatives by the deficit-eight usability test yields the recorded selected list."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightorder8terminal8part6-terminal8-160"),
                DeclarationHandle.Create(Prefix + "terminal8_160"),
                H("Terminal8 160"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Filtering this explicit batch of eight-edge representatives by the deficit-eight usability test yields the recorded selected list."))), DescribeRole.Theorem)),
        []));
}
