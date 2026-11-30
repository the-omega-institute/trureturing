using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Reliability;

internal sealed class CycleOverlapDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Reliability/CycleOverlap.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/wuliluolai2026reliability");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "The first question in Section 4 of Wu, Li, Luo and Lai, arXiv:2611.12302v1, asks how shared edges in a cycle basis can sharpen the coefficient bounds for all-terminal reliability. Pairing cycles gives explicit bounds using their overlap cardinalities.",
        H("Cycle overlap improves all-terminal reliability coefficient bounds"),
        Blocks(
            Resolution(
                "Let G be a connected multigraph with finite vertex and edge-label sets. Loops and distinct labels on parallel edges are allowed. Take any finite binary basis of simple cycles and partition its indices into singletons and pairs of distinct indices. Let m be the number of edges and v the number of vertices. For q the common failure probability, the ordinary polynomial R(q) sums q^|S|(1-q)^(m-|S|) over the sets S whose deletion leaves G connected. The normalized polynomial H(q) uses q^|S|(1-q)^(m-v+1-|S|) over the same sets, so R(q) = (1-q)^(v-1) H(q). A singleton of length c contributes 1+(c-1)q. A pair of lengths a and b sharing t labels contributes 1+(a+b-t-2)q+((a-1)(b-1)-binom(t,2))q^2. For every natural degree n, the coefficient of H is at most that of the product of these factors. The latter is at most the coefficient of the length-only product over all basis cycles. Adding the total number of shared edge labels, summed over paired blocks, to the degree-one coefficient of the overlap product gives the degree-one coefficient of the length-only product. The degree-one comparison is strict if any pair shares an edge."),
            Paragraph(Text("A cut among deleted labels gives a dependence of their binary cycle-incidence columns. When deletion preserves connectivity, each deleted edge closes a simple cycle with a surviving path, or forms a loop by itself. Testing any column relation on that cycle isolates the coefficient of the deleted edge. The resulting equivalence lets the colex shelling count the normalized coefficients by restriction faces. Their monomials give linearly independent classes in the cographic quotient, yielding the required Hilbert dimension inequality.")),
            Paragraph(Text("Each of two distinct simple cycles has an edge private to that cycle. The cycle relations remove those two variables from the spanning lists while keeping all shared labels. The surviving union bounds the linear contribution, and commutativity identifies the two orders of each unordered pair of distinct shared labels in the quadratic contribution. Products of spans indexed by distinct cycles can then be grouped by blocks and summed over all allocations of the total degree.")),
            Paragraph(Text("This bound uses overlaps within the chosen pairs. Optimizing the pairing or the cycle basis, using cutsets to sharpen deletable-set and spanning-tree estimates, and allowing unequal edge failure probabilities remain outside the result. The source-bound Reg audit remains unfinished under CLAUDE §3.9, with 11 DTR-Unregistered observations tracked in issue #36558."))),
        []));

    private static DocumentBlock Resolution(string statement, params DocumentBlock[] commentary) =>
        Describe.Lean(DescribeId.Create("graph-reliability-overlap"),
            DeclarationHandle.Create(Owner + "graph_reliability_overlap"),
            H("Overlap-sensitive bound for every reliability coefficient"),
            StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks([Paragraph(Text(statement)), .. commentary]), DescribeRole.Theorem,
            openProblemResolutionClaim: new OpenProblemResolutionClaim(
                ProblemSlugRef.Create("wu-li-luo-lai-2026-cycle-overlap-reliability"),
                ResolutionKind.Proved));
}
