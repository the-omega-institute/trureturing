using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Probability;

internal sealed class GraphParityReadoutDocument : IScribeDocumentDefinition
{
    private const string Gid = "D5/S3/Combinatorics/Probability/GraphParityReadout";

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Graph-anchor parity observations and independent-set counts",
        H("Exact finite overlap failure and joint total variation"), Blocks(
            Describe.Lean(DescribeId.Create("graph-anchor-token"),
                DeclarationHandle.Create(Gid + ".graph_anchor_token"),
                H("The actual anchor observation is its first-bit singleton"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any finite vertex type, finite edge-pair family and arbitrary raw binary panel, the anchor channel uses only the distinguished raw row and reads its first coordinate. The protected SynchronousParityErasure literal readout therefore returns precisely the singleton containing that coordinate, without requiring a parity assumption."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("graph-edge-token"),
                DeclarationHandle.Create(Gid + ".graph_edge_token"),
                H("Each actual edge observation detects two anchor agreements"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Fix a hidden bit e and suppose every raw two-bit row has parity e. The edge channel reads the second bit of the anchor and both endpoint rows. Since under common parity equality of second bits is equivalent to equality of first bits, its actual literal intersection token equals the anchor second-bit singleton exactly when both endpoints belong to the selected set of vertices agreeing with the anchor first bit. Otherwise it is empty. Thus the graph family uses at most three rows per channel and only a singleton bit projection."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("graph-failure-iff"),
                DeclarationHandle.Create(Gid + ".graph_failure_iff"),
                H("Failure of all actual edge observations is exactly independent selection"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For any homogeneous parity raw panel, failure means that every edge token is empty. By the literal edge-token equivalence, this happens if and only if no pair in the supplied finite edge family has both endpoints selected. The resulting finite-set predicate is the usual independent-set predicate when the pair family represents a simple undirected graph."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("graph-failure-card"),
                DeclarationHandle.Create(Gid + ".graph_failure_card"),
                H("The homogeneous raw failure fibre has twice the independent-set cardinality"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("The exact fibre bijection sends a homogeneous parity failure panel to the pair of its anchor first bit and the independent set of vertices agreeing with that bit. Given this pair, every vertex first bit is determined by membership or nonmembership and every second bit by the prescribed parity. The two maps are inverse. Therefore for either value of the hidden parity the number of homogeneous failure panels is exactly two times the number of independent vertex subsets, with no assumed enumeration or asymptotic estimate."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-graph-failure-probability"),
                DeclarationHandle.Create(Gid + ".actual_graph_failure_probability"),
                H("Actual failure probability equals the normalized independent-set count"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("Select the protected even or odd law by the hidden parity and form the actual joint finite output law with the graph sample sets. Summing over every token with all edge outputs empty gives the independent-set cardinality multiplied by one half to the power of the vertex cardinality. The theorem swaps the actual output and panel sums, uses the exact protected product weights of homogeneous panels (zero otherwise), and applies the fibre bijection; it is not merely a probability assigned to a separate combinatorial model."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("graph-failed-token-joint-eq"),
                DeclarationHandle.Create(Gid + ".graph_failed_token_joint_eq"),
                H("Each failed complete token has identical parity masses"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("For every complete graph observation tuple with all edge tokens empty, its mass under the actual even law equals its mass under the actual odd law. The common second-bit flip in every raw row is a permutation that preserves the anchor first bit and all edge nonagreement statuses, while it interchanges the protected parity product weights. Reindexing the full finite fibre sum proves equality."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("graph-success-exclusive"),
                DeclarationHandle.Create(Gid + ".graph_success_exclusive"),
                H("A successful complete graph token is parity exclusive"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(Paragraph(Text("If not all edge tokens are empty, at least one successful edge provides the second bit of the anchor while its first bit is always supplied by the anchor token. Two homogeneous panels of opposite parity cannot share such a complete token. Nonnegativity and the literal finite product-weight law imply that at least one of its two parity masses is zero, including unattainable tokens for which both are zero."))),
                DescribeRole.Theorem),
            Describe.Lean(DescribeId.Create("actual-graph-total-variation"),
                DeclarationHandle.Create(Gid + ".actual_graph_total_variation"),
                H("Exact actual graph-observation total variation via the independence polynomial"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(),
                Blocks(
                    Paragraph(Text("The half-sum of absolute differences of the protected even and odd complete graph-output masses, over every finite output tuple, is one minus the independent-set cardinality multiplied by one half to the power of the vertex cardinality. The proof uses exact normalization of each joint law, pointwise failed-token mass equality, pointwise success exclusivity, and the exact independent-set failure probability in each parity. This proves the literal observation counting identity at arbitrary finite graph size.")),
                    Paragraph(Text("In the written source OVERLAPPING_PARITY_RELIABILITY_GRAPH_POLYNOMIAL, Theorem 5.1 interprets this as one minus the independence polynomial at one divided by two to the number of vertices, and uses the known independent-set counting complexity. This module formalizes the exact graph counting realization and total variation, not the computational-complexity reduction, explicit stochastic Blackwell equivalence, weighted vertex-bundle extensions, or arbitrary-menu syndrome spectrum."))),
                DescribeRole.Theorem))));
}
