using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue;

internal sealed class EightCatalogueCoverageDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueCoverage.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked connected representatives and their weights form the catalogue for edge deficit eight.",
        H("Eight catalogue coverage"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightcataloguecoverage-groups-eq-entries"),
                DeclarationHandle.Create(Prefix + "groups_eq_entries"),
                H("Groups eq entries"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The concatenation of the grouped representatives equals the catalogue list."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightcataloguecoverage-entry-valid"),
                DeclarationHandle.Create(Prefix + "entry_valid"),
                H("Entry valid"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Each indexed catalogue representative passes the usability test at deficit eight."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightcataloguecoverage-entry-covered"),
                DeclarationHandle.Create(Prefix + "entry_covered"),
                H("Entry covered"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Every connected supported simple graph on a finite labelled carrier with positive edge count at most eight, and either twice that edge count at most eight or an edge-moving involution, is isomorphic to a catalogue entry."))), DescribeRole.Theorem)),
        []));
}
