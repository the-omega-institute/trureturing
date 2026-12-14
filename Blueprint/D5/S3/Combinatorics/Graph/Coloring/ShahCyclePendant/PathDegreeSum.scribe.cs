using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant;

internal sealed class PathDegreeSumDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/PathDegreeSum.";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Degree sums in graphs without ordinary paths on five, six, or seven vertices.",
        H("Degree sums under a path exclusion"),
        Blocks(
            Describe.Lean(DescribeId.Create("shah-short-path-degree-sum"),
                DeclarationHandle.Create(Prefix + "sum_count_le_of_no_short_path"),
                H("Degree sum bound"), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text(
                    "If the induced graph on a finite set S contains no ordinary path on m vertices, " +
                    "where m is five, six, or seven, the sum of degrees within S is at most (m − 2)|S|. " +
                    "A vertex of degree at most the floor of (m − 2)/2 can be deleted at that cost. " +
                    "If no such vertex exists, the ends of a longest path have a pair of adjacent indices " +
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
                DescribeRole.Theorem))));
}
