using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.MatchedInvolution;

internal sealed class CensusOrder12ADocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/MatchedInvolution/CensusOrder12A.";
    private static readonly LibraryNoteRef Source = LibraryNoteRef.Create("D5/L/GraphInvariants/andresrezan2026strictlymatched");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "At order 12, each certificate for a transposition count listed below covers six-element sets of unordered pairs of distinct vertices that are closed under the induced action of the normalized involution and in which that action moves every pair. A relabeling commuting with the involution sends each such set to a terminal representative. If that representative has no isolated vertex, its graph is isomorphic to a listed target.",
        H("Order 12 with 0 transpositions"),
        Blocks(
            Describe.Lean(DescribeId.Create("matched-involution-censusorder12a-order12k0"),
                DeclarationHandle.Create(Prefix + "order12k0"),
                H("Order 12 with 0 transpositions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At order 12, the certificate for 0 transpositions covers six-element sets of unordered pairs of distinct vertices that are closed under the induced action of the normalized involution and in which that action moves every pair. A relabeling commuting with the involution sends each such set to a terminal representative. If that representative has no isolated vertex, its graph is isomorphic to a listed target."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-censusorder12a-order12k1"),
                DeclarationHandle.Create(Prefix + "order12k1"),
                H("Order 12 with 1 transpositions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At order 12, the certificate for 1 transposition covers six-element sets of unordered pairs of distinct vertices that are closed under the induced action of the normalized involution and in which that action moves every pair. A relabeling commuting with the involution sends each such set to a terminal representative. If that representative has no isolated vertex, its graph is isomorphic to a listed target."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-censusorder12a-order12k2"),
                DeclarationHandle.Create(Prefix + "order12k2"),
                H("Order 12 with 2 transpositions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At order 12, the certificate for 2 transpositions covers six-element sets of unordered pairs of distinct vertices that are closed under the induced action of the normalized involution and in which that action moves every pair. A relabeling commuting with the involution sends each such set to a terminal representative. If that representative has no isolated vertex, its graph is isomorphic to a listed target."))), DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("matched-involution-censusorder12a-order12k3"),
                DeclarationHandle.Create(Prefix + "order12k3"),
                H("Order 12 with 3 transpositions"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text("At order 12, the certificate for 3 transpositions covers six-element sets of unordered pairs of distinct vertices that are closed under the induced action of the normalized involution and in which that action moves every pair. A relabeling commuting with the involution sends each such set to a terminal representative. If that representative has no isolated vertex, its graph is isomorphic to a listed target."))), DescribeRole.Theorem)),
        []));
}
