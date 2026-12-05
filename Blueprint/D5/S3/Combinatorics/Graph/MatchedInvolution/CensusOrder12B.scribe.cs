using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class CensusOrder12BDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrder12B.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At order 12, the checked rows cover the six-edge sets for the specified normal involution. Each terminal row gives an isolated vertex or an isomorphism to a listed support.",
        H("Order 12 with 4 transpositions"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-censusorder12b-order12k4"),
                DeclarationHandle.Create(Prefix + "order12k4"),
                H("Order 12 with 4 transpositions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At order 12, the checked rows cover the six-edge sets for the specified normal involution. Each terminal row gives an isolated vertex or an isomorphism to a listed support."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-censusorder12b-order12k5"),
                DeclarationHandle.Create(Prefix + "order12k5"),
                H("Order 12 with 5 transpositions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At order 12, the checked rows cover the six-edge sets for the specified normal involution. Each terminal row gives an isolated vertex or an isomorphism to a listed support."))), DescribeRole.Theorem)),
        []));
}
