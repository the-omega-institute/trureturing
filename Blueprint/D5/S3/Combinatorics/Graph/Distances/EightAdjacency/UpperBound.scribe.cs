using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances.EightAdjacency;

internal sealed class UpperBoundDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/EightAdjacency/UpperBound.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/khanhayathaidar2026adjacencyjoins");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Eight-adjacency generator repair.",
        H("Eight-adjacency generator repair"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("adjacency-distinguishers-outside-difference"),
                DeclarationHandle.Create(Owner + "distinguishers_eq_outside_diff_union_endpoints"),
                H("The distinguishers in a test set"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "For two distinct vertices, the distinguishers in a finite test set are the symmetric difference of "
                    + "their closed nonneighbor sets within the test set, together with the tested endpoints."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("eight-adjacency-repair-bound"),
                DeclarationHandle.Create(Owner + "adim_join_eight_size"),
                H("Finite upper bound for the join"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Let a finite simple graph have a feasible eight-adjacency generator in its one-vertex join. "
                    + "Both minima are finite. If the base dimension is s, the join dimension is at most s plus "
                    + "one, plus the integer part of the number of triples of an s-element set divided by 20, "
                    + "plus seven times the sum of s, the number of pairs of an s-element set, and one. "
                    + "Outside vertices with six basis nonneighbors have disjoint triple charges. Smaller deficiencies "
                    + "with at least two basis nonneighbors have distinct pair charges, and at most one has fewer than two. "
                    + "Adding each six-deficient vertex supplies its seventh nonneighbor. Include seven nonneighbors for each "
                    + "other deficient vertex and then add the apex."))),
                DescribeRole.Theorem)),
        []));
}
