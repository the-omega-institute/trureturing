using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class CensusOrder11Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrder11.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At order 11, the checked rows cover the six-edge sets for the specified normal involution. Each terminal row gives an isolated vertex or an isomorphism to a listed support.",
        H("Census at order 11"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-censusorder11-order11"),
                DeclarationHandle.Create(Prefix + "order11"),
                H("Census at order 11"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At order 11, the checked rows cover the six-edge sets for the specified normal involution. Each terminal row gives an isolated vertex or an isomorphism to a listed support."))), DescribeRole.Theorem)),
        []));
}
