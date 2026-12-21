using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class RootedProductAdjacencyTableDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/RootedProductAdjacencyTable.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/khanhayathaidar2026adjacencyjoins");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite rooted-factor rows determine all adjacency table entries of a rooted product.",
        H("All-k adjacency tables of heterogeneous rooted products"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("rooted-product-adjacency-budget"),
                DeclarationHandle.Create(Owner + "budget_iff"),
                H("Equivalence at every finite budget"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Take a finite simple base graph G on I and a finite simple graph H(i) on V(i) with root r(i) for each i. "
                        + "The product has vertices (i,x) with x in V(i). Within a copy it uses H(i), and between distinct copies it joins their roots exactly across a base edge. "
                        + "Adjacency distance is zero at equality, one on edges and two otherwise. For natural k,a,b,B with a and b at most k, a selected set S is feasible when it distinguishes every distinct pair at least k times, "
                        + "has at least a landmarks outside each open neighborhood, and at least b landmarks inside each closed neighborhood, as in Definition 3.1. "
                        + "A selected target itself is counted in both neighborhood tests. Section 3 identifies the intended strictly locating numbers with particular k=2, b=0 entries. The root bit distinguishes the factor positions needed for the product.")),
                    Paragraph(Text(
                        "Each row has a root-membership bit and nine counts capped at k: the number of selected nonroots, two within-copy minima indexed by whether exactly one target is a root, "
                        + "four local-versus-external minima indexed by local target root status and external adjacency to the local root, and two outside-open-neighborhood minima indexed by target root status. "
                        + "An empty target or pair class has minimum k. The external comparison is defined hypothetically, with distance one only from the local root when the external adjacency bit is true. "
                        + "Row cost is the smallest cardinality of one local set realizing every coordinate, with infinity for an unrealized row.")),
                    Paragraph(Text(
                        "There exists a feasible product set of size at most B if and only if there is one row per factor satisfying Compatible with sum of row costs at most B. "
                        + "The within-copy test adds neighboring selected roots only for mixed pairs. The cross-copy test adds the two local-external minima and selected roots in other copies distinguishing the two targets. "
                        + "The outside test adds selected nonroots and nonadjacent selected roots in other copies. The closed-neighborhood test adds adjacent selected roots to the local-external minimum for false external adjacency. "
                        + "Capping preserves all these threshold comparisons because the thresholds are at most k. Decomposing a feasible set gives compatible rows within budget. A finite total row cost gives simultaneous minimizers whose disjoint union is feasible and has exactly that cost."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("rooted-product-adjacency-table"),
                DeclarationHandle.Create(Owner + "adjacencyEntry_eq_tableEntry"),
                H("Exact adjacency table for every multiplicity"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For the same heterogeneous rooted factors, every natural k and all natural a,b at most k, adjacencyEntry of the rooted product equals tableEntry G H r k a b in the extended natural numbers. "
                        + "The former is the infimum of feasible selected-set cardinalities. The latter enumerates realized rows in each factor, tests compatibility on the base graph and minimizes the sum of their least costs. "
                        + "Both entries have infinity when their feasible family is empty. Equality follows from the equivalence at every finite budget, including zero. The case a=b=0 gives the k-adjacency dimension.")),
                    Paragraph(Text(
                        "There are at most 2(k+1)^9 possible row codes per factor, including singleton and disconnected factors. The ordinary unrooted table of Definition 3.1 alone does not determine a rooted-product table. "
                        + "For base K₂ and two copies of P₃, rooting both at an endpoint gives P₆ with adjacency dimension two, and rooting both at the middle gives two adjacent centers each with two leaves and adjacency dimension three. "
                        + "The unrooted factors agree in both constructions. The result resolves the rooted-product clause of Section 9."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("khan-hayat-haidar-2026-rooted-product-adjacency-table"),
                    ResolutionKind.Proved))),
        []));
}
