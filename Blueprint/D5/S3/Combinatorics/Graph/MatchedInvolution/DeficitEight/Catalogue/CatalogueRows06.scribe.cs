using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue;

internal sealed class CatalogueRows06Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows06.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked connected representatives and their weights form the catalogue for edge deficit eight.",
        H("Catalogue rows06"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-cataloguerows06-tags-eq6"),
                DeclarationHandle.Create(Prefix + "tags_eq6"),
                H("Tags eq6"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The calculated degree tags for this batch agree with its recorded tag list."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-cataloguerows06-weights-eq6"),
                DeclarationHandle.Create(Prefix + "weights_eq6"),
                H("Weights eq6"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The checked entry weights for this batch agree with its recorded list of least positive edge and vertex contributions."))), DescribeRole.Theorem)),
        []));
}
