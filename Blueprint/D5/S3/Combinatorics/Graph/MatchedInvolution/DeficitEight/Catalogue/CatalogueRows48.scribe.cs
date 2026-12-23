using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue;

internal sealed class CatalogueRows48Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows48.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked connected representatives and their weights form the catalogue for edge deficit eight.",
        H("Catalogue rows48"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-cataloguerows48-rows48"),
                DeclarationHandle.Create(Prefix + "rows48"),
                H("Catalogue rows"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The labelled connected graph representatives used in the catalogue's weight and coverage proofs."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-cataloguerows48-tags48"),
                DeclarationHandle.Create(Prefix + "tags48"),
                H("Degree tags"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The degree tags used as certificate inputs for the catalogue's isomorphism separation."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-cataloguerows48-weights48"),
                DeclarationHandle.Create(Prefix + "weights48"),
                H("Weight inputs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The edge and vertex contribution pairs used in the catalogue's dependent weight agreement."))), DescribeRole.Definition)),
        []));
}
