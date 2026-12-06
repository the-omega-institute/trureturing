using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution.DeficitEight.Catalogue;

internal sealed class CatalogueSeparation04Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/DeficitEight/Catalogue/CatalogueSeparation04.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Degree invariance and checked finite isomorphism search separate the catalogue representatives.",
        H("Catalogue separation04"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-catalogueseparation04-separation4"),
                DeclarationHandle.Create(Prefix + "separation4"),
                H("Separation4"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("For every index in this batch and every catalogue index, the separation test succeeds, allowing equal indices and excluding isomorphism between different indices."))), DescribeRole.Theorem)),
        []));
}
