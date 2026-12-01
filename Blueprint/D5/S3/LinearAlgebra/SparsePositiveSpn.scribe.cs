using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;

internal sealed class SparsePositiveSpnDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/LinearAlgebra/SparsePositiveSpn";
    private const string Digest = "SPN decompositions from sparse positive entries and graphs of cycle rank at most two.";

    private static DocumentBlock Node(string declaration, string heading, string prose) =>
        Describe.Lean(
            DescribeId.Create(declaration.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + declaration),
            H(heading),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))),
            DescribeRole.Theorem);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Sparse positive entries and SPN graphs"),
        Blocks(
            Paragraph(Text("The matrices have real entries and finite index types. A matrix supported on "
                + "a simple graph has zero entries at distinct nonadjacent vertices. An SPN graph requires every "
                + "such copositive matrix to be SPN. Edges may carry zero entries, and the summands have unrestricted support.")),
            Node("spn_of_zero_row", "Restoring a zero row and column",
                "Let A be symmetric and let row r vanish identically. If the principal block obtained by deleting r is SPN, then A is SPN by extending both summands by zero."),
            Node("spn_of_partition", "Combining principal blocks",
                "Let A be symmetric and f a map from its index type to a finite label type. If every principal block on a fiber of f is SPN and all entries between different fibers are nonnegative, then A is SPN. Extend the fiber decompositions by zero and put the cross-fiber entries in the nonnegative summand."),
            Node("spn_of_positive_endpoints", "At most four positive-entry endpoints",
                "Let A be copositive and R a finite set of at most four indices. If both endpoints of every strictly positive off-diagonal entry lie in R, then A is SPN. Eliminate an index outside R. A positive diagonal pivot allows scalar Schur elimination of the nonpositive incident row, which creates no positive pair outside R. A zero diagonal forces the incident row to vanish. Induction ends at the order-four SPN theorem."),
            Node("spn_of_two_positive_pairs", "At most two positive unordered pairs",
                "Let A be copositive and E a finite set of at most two unordered pairs containing every pair of distinct indices with a strictly positive entry. Then A is SPN because the union of the pair endpoints has cardinality at most four."),
            Node("of_connected_edge_bound", "Connected support with at most one more edge than vertices",
                "A finite connected simple graph G is SPN if its edge count is at most its vertex count plus one. For a copositive matrix supported on G, extend a spanning forest of the graph of negative entries to a spanning tree of G. Positive pairs internal to a negative component lie outside that tree, and G has at most two edges outside the spanning tree. Apply the two-pair result within each negative component and combine the blocks across nonnegative entries."),
            Node("of_component_cycle_rank_le_two", "Cycle rank at most two in each component",
                "Let G be a finite simple graph. If each connected component has at most one more edge than vertices, equivalently cycle rank at most two, then G is SPN. Apply the connected edge bound to each native component graph and combine the component decompositions across the zero entries between components."))));
}
