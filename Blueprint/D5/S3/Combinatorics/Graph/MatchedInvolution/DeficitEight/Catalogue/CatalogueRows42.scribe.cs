using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue;

internal sealed class CatalogueRows42Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows42.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked connected representatives and their weights form the catalogue for edge deficit eight.",
        H("Catalogue rows42"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-cataloguerows42-tags-eq42"),
                DeclarationHandle.Create(Prefix + "tags_eq42"),
                H("Tags eq42"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The calculated degree tags for this batch agree with its recorded tag list."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-cataloguerows42-weights-eq42"),
                DeclarationHandle.Create(Prefix + "weights_eq42"),
                H("Weights eq42"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The checked entry weights for this batch agree with its recorded list of least positive edge and vertex contributions."))), DescribeRole.Theorem)),
        []));
}
