using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue;

internal sealed class EightCatalogueRowsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueRows.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked connected representatives and their weights form the catalogue for edge deficit eight.",
        H("Eight catalogue rows"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightcataloguerows-tags-eq"),
                DeclarationHandle.Create(Prefix + "tags_eq"),
                H("Tags eq"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The degree tags of the concatenated entries equal the concatenated checked tag lists."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightcataloguerows-weights-eq-entries"),
                DeclarationHandle.Create(Prefix + "weights_eq_entries"),
                H("Weights eq entries"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("Mapping the entry-weight function over the concatenated catalogue yields the exact numerical weight list."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-eightcataloguerows-tagat-eq"),
                DeclarationHandle.Create(Prefix + "tagAt_eq"),
                H("Tag at eq"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At each valid catalogue index the stored tag equals the degree tag of that entry."))), DescribeRole.Theorem)),
        []));
}
