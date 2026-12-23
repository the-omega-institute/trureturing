using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Distances;

internal sealed class HierarchicalProductAdjacencyTableDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Distances/HierarchicalProductAdjacencyTable.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/GraphMetrics/khanhayathaidar2026adjacencyjoins");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Simultaneous marked-factor rows determine every adjacency table entry of a hierarchical product.",
        H("All-k adjacency tables of marked hierarchical products"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("hierarchical-product-adjacency-budget"),
                DeclarationHandle.Create(Owner + "budget_iff"),
                H("Equivalence at every finite budget"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "Take finite simple graphs G and H with decidable vertex equality and adjacency, and any marked subset U of V(G). "
                        + "The hierarchical product of arXiv:2101.10012v2, §2.1, has vertex set V(G) × V(H) and uses G-edges within each H-indexed layer. "
                        + "Between distinct layers it joins copies of the same marked vertex exactly across an H-edge. Empty U gives disjoint copies of G, singleton U gives the rooted product, "
                        + "and full U gives the Cartesian product. The theorem allows arbitrary proper markings and empty or disconnected factors.")),
                    Paragraph(Text(
                        "Use the adjacency distance of arXiv:2612.29991v1, Definition 3.1, with values zero at equality, one on edges and two otherwise. "
                        + "For all natural k, a, b and B with a ≤ k and b ≤ k, feasibility means at least k distinguishers per distinct pair, at least a selected vertices outside each open neighborhood, "
                        + "and at least b inside each closed neighborhood. A selected target itself counts in both neighborhood tests.")),
                    Paragraph(Text(
                        "Give every marked vertex its own class and all unmarked vertices one class. With c = |U| + 1, a row has c class counts, c² minima for distinct ordered local pairs, "
                        + "c² minima for local targets compared against external rules, and c minima for the outside-open-neighborhood counts. "
                        + "Each external rule gives distance one at a specified marked class and two elsewhere, or distance two at every class. "
                        + "Every coordinate lies in Fin(k+1), and the minimum over an empty target class or pair class has value k. "
                        + "The cost of a row is the least size of one local set realizing all its coordinates, with infinity for an unrealized row.")),
                    Paragraph(Text(
                        "For a pair in one layer, combine its local minimum with the counts of outside classes whose two external distances differ. "
                        + "For two distinct layers, add the two local-external minima and the separating class counts from all other layers. "
                        + "For the outside-open constraint add externally nonadjacent counts to the local outside minimum. "
                        + "For the closed-neighborhood constraint add externally adjacent counts to the local minimum for the constant-two rule. "
                        + "The cap preserves comparisons against k, a and b. A feasible set of size at most B exists exactly when one compatible row per layer has total least cost at most B. "
                        + "Partitioning a feasible set gives these rows. Finite total cost gives simultaneous local minimizers whose disjoint union is feasible and attains that cost."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("hierarchical-product-adjacency-table"),
                DeclarationHandle.Create(Owner + "adjacencyEntry_eq_tableEntry"),
                H("Exact extended-natural adjacency table"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromRepo(Source),
                Blocks(
                    Paragraph(Text(
                        "For the same factors and marking and all natural k, a and b with a ≤ k and b ≤ k, adjacencyEntry of the hierarchical product equals tableEntry G U H k a b in ENat. "
                        + "The finite optimizer enumerates realized rows, tests compatibility and minimizes the sum of the row costs. "
                        + "The comparison at every finite B, including zero, gives equality also at infinity, which represents infeasibility. "
                        + "The result includes k = 0 and yields k-adjacency dimension at a = b = 0.")),
                    Paragraph(Text(
                        "For P₃ on vertices 0–1–2 over K₂, the recorded probe gave entries 2 and 3 at (k,a,b) = (1,0,0) for markings {0,2} and {0,1}, respectively. "
                        + "The ordinary unmarked factor tables agree. At (7,0,0) the six-vertex product is infeasible because a pair can have at most six distinguishers. "
                        + "The equality resolves the hierarchical-product clause of Section 9. The ordinary link case follows from the heterogeneous rooted-product table by using K₂ for the base."))),
                DescribeRole.Theorem,
                new OpenProblemResolutionClaim(
                    ProblemSlugRef.Create("khan-hayat-haidar-2026-hierarchical-product-adjacency-table"),
                    ResolutionKind.Proved))),
        []));
}
