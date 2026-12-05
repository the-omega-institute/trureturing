using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class CensusOrder06Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrder06.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At order 6, the checked rows cover the six-edge sets for the specified normal involution. Each terminal row gives an isolated vertex or an isomorphism to a listed support.",
        H("Census at order 6"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-censusorder06-order06"),
                DeclarationHandle.Create(Prefix + "order06"),
                H("Census at order 6"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At order 6, the checked rows cover the six-edge sets for the specified normal involution. Each terminal row gives an isolated vertex or an isomorphism to a listed support."))), DescribeRole.Theorem)),
        []));
}
