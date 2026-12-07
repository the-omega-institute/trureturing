using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue;

internal sealed class CatalogueWeightChecksDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueWeightChecks.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked connected representatives and their weights form the catalogue for edge deficit eight.",
        H("Catalogue weight checks"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-catalogueweightchecks-edgecount-of-oriented"),
                DeclarationHandle.Create(Prefix + "edgeCount_of_oriented"),
                H("Edge count of oriented"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The checked oriented list of distinct edges gives the graph's edge count."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-catalogueweightchecks-localfast-of-compact-witness"),
                DeclarationHandle.Create(Prefix + "localFast_of_compact_witness"),
                H("Local fast of compact witness"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The compact checked witness certifies the local edge-moving involution."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-catalogueweightchecks-entryweight-of-local-true"),
                DeclarationHandle.Create(Prefix + "entryWeight_of_local_true"),
                H("Entry weight of local true"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("A positive local-witness decision gives the single-copy edge and vertex weights."))), DescribeRole.Theorem)),
        []));
}
