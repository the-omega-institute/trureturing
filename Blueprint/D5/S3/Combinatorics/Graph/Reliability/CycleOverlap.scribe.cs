using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Graph.Reliability;

internal sealed class CycleOverlapDocument : IScribeDocumentDefinition
{
    private const string Owner = "D5/S3/Combinatorics/Graph/Reliability/CycleOverlap.";
    private static readonly LibraryNoteRef Source =
        LibraryNoteRef.Create("D5/L/FiniteGeometry/wuliluolai2026reliability");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "In Section 4, Wu, Li, Luo and Lai ask how shared edges in a cycle basis can sharpen the all-terminal reliability bounds. Pairing cycles gives explicit bounds using their overlap cardinalities.",
        H("Cycle overlap improves all-terminal reliability coefficient bounds"),
        Blocks(
            Node("graph_reliability_overlap", "Overlap-sensitive bound for every reliability coefficient",
                "Let G be a connected multigraph with finite vertex and edge-label sets. Loops and distinct labels on parallel edges are allowed. Take any finite binary basis of simple cycles and partition its indices into singletons and pairs of distinct indices. Let m be the number of edges and v the number of vertices. For q the common failure probability, the ordinary polynomial R(q) sums q^|S|(1-q)^(m-|S|) over the sets S whose deletion leaves G connected. The normalized polynomial H(q) uses q^|S|(1-q)^(m-v+1-|S|) over the same sets, so R(q) = (1-q)^(v-1) H(q). A singleton of length c contributes 1+(c-1)q. A pair of lengths a and b sharing t labels contributes 1+(a+b-t-2)q+((a-1)(b-1)-binom(t,2))q^2. For every natural degree n, the coefficient of H is at most that of the product of these factors. The latter is at most the coefficient of the length-only product over all basis cycles. Adding the total number of shared edge labels, summed over paired blocks, to the degree-one coefficient of the overlap product gives the degree-one coefficient of the length-only product. The degree-one comparison is strict if any pair shares an edge."),
            Paragraph(Text("Two distinct simple cycles each have a private edge. Use the cycle relations to remove those two edges. Their surviving union bounds the linear contribution, and commutativity identifies the two orders of each unordered pair of distinct shared labels in the quadratic contribution. Products of spans indexed by distinct cycles can then be grouped by blocks and summed over all allocations of the total degree."))),
        []));

    private static DocumentBlock Node(string name, string title, string prose) =>
        Describe.Lean(DescribeId.Create(name.Replace('_', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Owner + name),
            H(title), StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(Source),
            Blocks(Paragraph(Text(prose))), DescribeRole.Theorem);
}
