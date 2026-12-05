using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class CensusOrder09Document : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrder09.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At order 9, the checked rows cover the six-edge sets for the specified normal involution. Each terminal row gives an isolated vertex or an isomorphism to a listed support.",
        H("Census at order 9"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-censusorder09-order09"),
                DeclarationHandle.Create(Prefix + "order09"),
                H("Census at order 9"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At order 9, the checked rows cover the six-edge sets for the specified normal involution. Each terminal row gives an isolated vertex or an isomorphism to a listed support."))), DescribeRole.Theorem)),
        []));
}
