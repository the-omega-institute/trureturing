using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant;

internal sealed class PathDegreeSumDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/PathDegreeSum.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Degree sums and complement embeddings under a short path exclusion.",
        H("Degree sums under a path exclusion"),
        Blocks(
            Describe.Lean(DescribeId.Create("shah-short-path-degree-sum"),
                DeclarationHandle.Create(Prefix + "sum_count_le_of_no_short_path"),
                H("Degree sum bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If the induced graph on a finite set S contains no ordinary path on m vertices, " +
                    "where m is five, six, or seven, the sum of degrees within S is at most (m − 2)|S|. " +
                    "A vertex of degree at most the floor of (m − 2)/2 can be deleted at that cost. " +
                    "If no such vertex exists, the ends of a longest path have a common index in their two neighbor index sets " +
                    "that close the path into a cycle. Any edge to a vertex outside the cycle would extend " +
                    "the longest path, so the cycle's vertex set can be removed as an isolated set."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shah-seven-path-degree-deficit"),
                DeclarationHandle.Create(Prefix + "sum_count_add_mod_six_le_of_no_pathSeven"),
                H("Remainder bound for seven-vertex paths"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Without an ordinary seven-vertex path, the degree sum plus the remainder of |S| " +
                    "modulo six is at most 5|S|. Deleting one vertex costs at most four from the degree sum. " +
                    "Removing an isolated set of six vertices preserves the remainder, and a smaller " +
                    "isolated set saves at least five. At |S| = 16 the bound on the degree sum is 76."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shah-complement-seven-path"),
                DeclarationHandle.Create(Prefix + "blue_pathSeven_of_no_red_pathSeven"),
                H("Seven-vertex path in the complement"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "On ten or more vertices, the absence of an ordinary seven-vertex path forces one in the " +
                    "complement. On ten vertices the degree-sum bounds force a six-vertex path if the complement " +
                    "also avoids a seven-vertex path. A chord from either end would supply a third possible " +
                    "endpoint on the same vertex set. The complement would then contain a seven-vertex path " +
                    "alternating with four outside vertices. Without such chords each end has only one " +
                    "neighbor in the original graph, which allows a path in the complement through both ends."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("shah-complement-octagon-at-vertex"),
                DeclarationHandle.Create(Prefix + "blue_octagon_through_of_no_red_pathSeven"),
                H("Complement octagon through a specified vertex"), StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(), Blocks(Paragraph(Text(
                    "Suppose S has at least sixteen vertices, its induced graph contains no ordinary seven-vertex " +
                    "path, and a vertex x in S has at least eight neighbors in the complement within S. The " +
                    "complement then has an octagon in S beginning at x. If x has at most five original " +
                    "neighbors, its complement neighborhood contains a seven-vertex path. Otherwise the " +
                    "crossing bounds force a complement path with both ends in that neighborhood. Either path " +
                    "closes at x."))),
                DescribeRole.Theorem))));
}
