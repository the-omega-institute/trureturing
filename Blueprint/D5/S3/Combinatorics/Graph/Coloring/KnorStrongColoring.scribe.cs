using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring;

internal sealed class KnorStrongColoringDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/KnorStrongColoring.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "An induced matching of three edges determines the planted form of every cubic order-ten graph with a strong six-coloring.",
        H("Strong edge coloring at order ten"),
        Blocks(
            Describe.Lean(DescribeId.Create("cubic-induced-matching-bound"),
                DeclarationHandle.Create(Prefix + "cubic_inducedMatching_bound"),
                H("The induced matching bound"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("In a finite simple cubic graph of order n, an induced matching of s edges satisfies 10s ≤ 3n. Its 2s endpoints each send two edges to the complement, which has total degree 3(n − 2s)."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("order-ten-planted-classification"),
                DeclarationHandle.Create(Prefix + "orderTen_planted_classification"),
                H("The planted presentations"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Every simple cubic graph on ten vertices with a strong coloring in at most six colors is isomorphic to a presentation formed by choosing one of three patterns and one of fifteen perfect matchings. A class of three edges saturates the cross-edge bound. Its six endpoints subdivide a loopless cubic multigraph on four vertices. Opposite edge multiplicities agree and the three multiplicities incident to one vertex sum to three. Relabeling reduces the multiplicities to (3,0,0), (2,1,0), and (1,1,1). Pairing the six subdividers restores the matching."))),
                DescribeRole.Theorem))));
}
