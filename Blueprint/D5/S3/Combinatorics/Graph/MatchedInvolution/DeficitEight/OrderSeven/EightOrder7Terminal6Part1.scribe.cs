using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.OrderSeven;

internal sealed class EightOrder7Terminal6Part1Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/OrderSeven/EightOrder7Terminal6Part1.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked terminal filtering at order seven and edge count 6.",
        H("Eight order7terminal6part1"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightorder7terminal6part1-terminal6-16"),
                DeclarationHandle.Create(Prefix + "terminal6_16"),
                H("Terminal6 16"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Filtering this explicit batch of 6-edge representatives by the deficit-eight usability test yields the recorded selected list."))), DescribeRole.Theorem)),
        []));
}
