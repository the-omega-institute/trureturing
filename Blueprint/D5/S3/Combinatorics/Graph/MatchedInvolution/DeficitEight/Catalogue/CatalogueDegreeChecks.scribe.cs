using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue;

internal sealed class CatalogueDegreeChecksDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueDegreeChecks.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Checked connected representatives and their weights form the catalogue for edge deficit eight.",
        H("Catalogue degree checks"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-cataloguedegreechecks-degreebylist-eq"),
                DeclarationHandle.Create(Prefix + "degreeByList_eq"),
                H("Degree by list eq"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For the represented graph, the degree computed from the label list equals the graph degree under the stated conditions."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-cataloguedegreechecks-degreetag-eq-by-list"),
                DeclarationHandle.Create(Prefix + "degreeTag_eq_by_list"),
                H("Degree tag eq by list"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("The compact label-based test computes the degree tag."))), DescribeRole.Theorem)),
        []));
}
