using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue;

internal sealed class CatalogueSeparation46Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueSeparation46.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Degree invariance and checked finite isomorphism search separate the catalogue representatives.",
        H("Catalogue separation46"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-catalogueseparation46-separation46"),
                DeclarationHandle.Create(Prefix + "separation46"),
                H("Separation46"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every index in this batch and every catalogue index, the separation test succeeds, allowing equal indices and excluding isomorphism between different indices."))), DescribeRole.Theorem)),
        []));
}
