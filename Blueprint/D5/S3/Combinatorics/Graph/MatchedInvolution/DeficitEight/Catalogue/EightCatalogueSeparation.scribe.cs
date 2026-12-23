using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue;

internal sealed class EightCatalogueSeparationDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/EightCatalogueSeparation.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Degree invariance and checked finite isomorphism search separate the catalogue representatives.",
        H("Eight catalogue separation"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-eightcatalogueseparation-separate-of-iso"),
                DeclarationHandle.Create(Prefix + "separate_of_iso"),
                H("Separate of iso"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("If different valid entry indices represent isomorphic graphs, the separation test returns false."))), DescribeRole.Theorem)),
        []));
}
