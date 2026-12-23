using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue;

internal sealed class EightCatalogueDistinctDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueDistinct.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Degree invariance and checked finite isomorphism search separate the catalogue representatives.",
        H("Eight catalogue distinct"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightcataloguedistinct-entry-unique"),
                DeclarationHandle.Create(Prefix + "entry_unique"),
                H("Entry unique"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every two different valid catalogue indices, the represented graphs are not isomorphic."))), DescribeRole.Theorem)),
        []));
}
