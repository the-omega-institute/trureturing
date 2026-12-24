using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class SpliceAdjacencyTableDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/SpliceAdjacencyTable.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/khanhayathaidar2026adjacencyjoins");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite rooted-factor rows determine the adjacency table after the roots are identified.",
        H("All-k adjacency tables of heterogeneous splices"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("splice-adjacency-compatible"),
                DeclarationHandle.Create(Owner + "feasible_iff_compatible"),
                H("Feasibility from simultaneous factor rows"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Identify the specified roots of a finite family of finite simple graphs to one common vertex. The factor edges survive and nonroots of different factors are nonadjacent. "
                        + "The common root has degree equal to the sum of the factor root degrees. Each nonroot retains its local degree. "
                        + "The rooted product instead keeps the roots as distinct vertices.")),
                    Paragraph(Text(
                        "For positive k and natural a,b at most k, feasibility requires at least k distinguishers of every distinct pair, a selected vertices outside each open neighborhood and b inside each closed neighborhood. "
                        + "Adjacency distance is zero at equality, one on edges and two otherwise. A selected target counts in both neighborhood tests. "
                        + "Use the existing rooted-factor rows with their root-membership bit, nine counts capped at k and empty-class minimum k. Local sets agree on one root bit e and their nonroots assemble disjointly.")),
                    Paragraph(Text(
                        "The root-target field for false external adjacency counts selected root neighbors and the selected root itself. The root's outside field counts selected nonneighbors and the selected root itself. "
                        + "Subtract the bit from each capped field to obtain L and R, the selected nonroot neighbor and nonneighbor counts capped at k minus the bit. "
                        + "Pairs of nonroots in one factor need only their local minimum. For a root and a nonroot, the mixed-pair local minimum is augmented by L from the other factors.")),
                    Paragraph(Text(
                        "For nonroots in different factors, the two local closed-neighborhood counts among selected nonroots are added. The selected common root contributes once exactly when its adjacency to the two targets differs. "
                        + "For a given pair this is the smaller of the two sums of local-external counts using the same hypothetical bit in both factors. Thus both matching-bit sums of capped minima must meet k. "
                        + "This recovers the shared-root correction even when the minimizing targets depend on the bit.")),
                    Paragraph(Text(
                        "For a nonroot target, the outside test adds selected nonroots from the other factors to its local outside count. Its closed-neighborhood test uses the local-external minimum for nonroot targets and false external adjacency. "
                        + "At the common root, the tests add the bit once to the sum of R for the open-neighborhood complement and to the sum of L for the closed neighborhood. "
                        + "The cap preserves these comparisons at thresholds at most k. In the mixed-pair test the local minimum already accounts for the selected-root bit."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("splice-adjacency-restricted-rows"),
                DeclarationHandle.Create(Owner + "feasible_iff_restricted_rows"),
                H("Rows of a global selected set"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "Restrict a global set to each factor, including the common root in each restriction exactly when it was selected globally. "
                    + "The original set is feasible exactly when the rows of these restrictions pass the splice tests with that root bit."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("splice-adjacency-budget"),
                DeclarationHandle.Create(Owner + "budget_iff"),
                H("Equivalence at every finite budget"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(Paragraph(Text(
                    "A feasible splice set of size at most B exists exactly when compatible rows have adjusted total cost at most B. "
                    + "Each factor cost is the least cardinality of a single local set realizing the whole row, with infinity for an unrealized row. "
                    + "Subtract the common selected-root bit from each factor cost and add it once globally. Infinite costs stay infinite. "
                    + "Restriction gives the forward budget bound. Finite total cost gives simultaneous row minimizers that assemble to a feasible set of exactly that cost."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("splice-adjacency-table"),
                DeclarationHandle.Create(Owner + "adjacencyEntry_eq_tableEntry"),
                H("Exact table entries including infinity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For every positive k and natural a,b at most k, the extended-natural minimum of feasible splice cardinalities equals the minimum adjusted cost over the two root-bit choices and compatible realized rows. "
                        + "The equality follows from comparison at every finite budget, including zero. An empty feasible family has entry infinity. Singleton and disconnected factors are allowed, and an empty family leaves the common vertex.")),
                    Paragraph(Text(
                        "The ordinary unrooted factor tables cannot distinguish two copies of the three-vertex path with endpoint roots from the same two paths with middle roots. "
                        + "Endpoint identification gives the five-vertex path with adjacency dimension two. Middle identification gives the four-leaf star with adjacency dimension three. "
                        + "These are the entries at k=1 and a=b=0. The equality resolves the splice clause of Section 9."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("khan-hayat-haidar-2026-splice-adjacency-table"),
                    ResolutionKind.Proved))),
        []));
}
