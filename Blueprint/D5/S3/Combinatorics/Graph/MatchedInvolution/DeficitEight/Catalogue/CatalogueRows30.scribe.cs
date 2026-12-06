using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue;

internal sealed class CatalogueRows30Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueRows30.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked connected representatives and their weights form the catalogue for edge deficit eight.",
        H("Catalogue rows30"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-cataloguerows30-rows30"),
                DeclarationHandle.Create(Prefix + "rows30"),
                H("Catalogue rows"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The labelled connected graph representatives used in the catalogue's weight and coverage proofs."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-cataloguerows30-tags30"),
                DeclarationHandle.Create(Prefix + "tags30"),
                H("Degree tags"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The degree tags used as certificate inputs for the catalogue's isomorphism separation."))), DescribeRole.Definition),
            Describe.Lean(DescribeId.Create("matched-involution-cataloguerows30-weights30"),
                DeclarationHandle.Create(Prefix + "weights30"),
                H("Weight inputs"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The edge and vertex contribution pairs used in the catalogue's dependent weight agreement."))), DescribeRole.Definition)),
        []));
}
