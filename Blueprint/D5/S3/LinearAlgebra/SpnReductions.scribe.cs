using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.LinearAlgebra;

internal sealed class SpnReductionsDocument : IScribeDocumentDefinition
{
    private const string Prefix = "D5/S3/LinearAlgebra/SpnReductions.";

    private static DocumentBlock Node(string selector, string heading, DescribeRole role, string prose) =>
        Describe.Lean(
            DescribeId.Create("spn-reductions-" + selector.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Prefix + selector),
            H(heading),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))),
            role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader("D5/S3/LinearAlgebra/SpnReductions",
            "Matrix reductions for the classification of finite simple SPN graphs.",
            "evidence-not-specified-by-formal-manifest"),
        H("Copositivity, vertex splitting and negative-row elimination"),
        Blocks(
            Paragraph(Text("All index types are finite, and all matrix entries are real. COP means symmetric and nonnegative quadratic form on every nonnegative vector. SPN means a sum of a positive semidefinite matrix and a symmetric entrywise nonnegative matrix.")),
            Node("SupportedOn", "Weak graph support", DescribeRole.Definition,
                "The matrix entry at distinct nonadjacent vertices is zero. Graph edges may have zero entries. The diagonal is unrestricted by graph support."),
            Node("SPNGraph", "SPN graph", DescribeRole.Definition,
                "Every copositive matrix supported on the graph has an SPN decomposition. The summands have no individual graph support constraint."),
            Node("cop_congr_nonneg", "Copositive congruence", DescribeRole.Theorem,
                "For any finite rectangular real entrywise nonnegative matrix L and copositive A, the matrix LᵀAL is copositive. The quadratic form tests A on Lx, which is nonnegative for every nonnegative x."),
            Node("spn_congr_nonneg", "SPN congruence", DescribeRole.Theorem,
                "For any such L and SPN A, the matrix LᵀAL is SPN. The PSD term remains PSD by congruence and every entry of the other term is a sum of nonnegative products."),
            Node("borderMatrix", "Bordering by one coordinate", DescribeRole.Definition,
                "On Option I, the distinguished diagonal is α, the distinguished incident row and column are b, and the residual principal block is Q."),
            Node("regularize", "Diagonal regularization", DescribeRole.Definition,
                "Regularize A by adding ε times the identity of the same matrix dimension."),
            Node("regularize_apply_diag", "Regularized diagonal", DescribeRole.Theorem,
                "The diagonal entry at any index i is Aᵢᵢ+ε."),
            Node("regularize_apply_offdiag", "Regularized off-diagonal entries", DescribeRole.Theorem,
                "For distinct indices i,j, the entry remains Aᵢⱼ."),
            Node("spn_of_regularize", "Removal of strictification", DescribeRole.Theorem,
                "If A+εI is SPN for every real ε>0, then A is SPN. The inverse image of the closed SPN cone under this continuous affine matrix map is closed and contains every positive ε, hence contains zero."),
            Node("splitCollapse", "Two-coordinate identification", DescribeRole.Definition,
                "On Option (Option I), the outer none and some none both map to none. Each some (some i) maps to some i."),
            Node("splitDuplication", "Duplication matrix", DescribeRole.Definition,
                "The entry at old coordinate i and new coordinate j is one if the collapse of i equals j, and zero otherwise."),
            Node("splitDuplication_mulVec", "Action of duplication", DescribeRole.Theorem,
                "For every real vector on the contracted index type, multiplication by the duplication matrix copies its distinguished coordinate to both split coordinates and preserves the residual vector."),
            Node("splitMatrix", "Split matrix", DescribeRole.Definition,
                "For a symmetric matrix with distinguished diagonal α and residual block C, specify vectors b,c and real t. On the two distinguished coordinates followed by the residual block, the diagonal entries are α+t,t, the mutual entry is −t, the incident rows are b and c, and the residual block is C."),
            Node("splitMatrix_quad", "Quadratic identity", DescribeRole.Theorem,
                "For symmetric A and incident weights b+c equal to the original incident row, the split quadratic form at arbitrary real x,z,y equals the original form at x,y plus t(z−x)²+2(z−x)cᵀy. Here x,z are the two distinguished coordinates and y is the residual vector."),
            Node("cop_splitMatrix_regularize", "Copositive split lift", DescribeRole.Theorem,
                "For copositive A, every ε>0, and t>(sum of cᵢ²)/ε, split the regularized matrix A+εI. Completing the square gives the lower bound εx²+(ε−(sum of cᵢ²)/t) times the sum of yᵢ². This is nonnegative for every nonnegative x,z,y by the finite Cauchy–Schwarz inequality. The residual blocks may be singular, and the incident weights have arbitrary signs."),
            Node("splitMatrix_compress", "Exact compression", DescribeRole.Theorem,
                "For symmetric A and b+c equal to the original incident weights, duplication congruence of the split matrix equals A for every real t. The mutual penalty cancels when the two coordinates are identified."),
            Node("spn_of_split_regularize", "Return to the original matrix", DescribeRole.Theorem,
                "Given copositive A and incident splitting b+c, if the split of A+εI with t=1+(sum of cᵢ²)/ε is SPN for every ε>0, compression gives SPN for A+εI at each ε. Closedness gives SPN for A."),
            Node("mono", "Edge deletion", DescribeRole.Theorem,
                "For two graphs on the same finite vertex type with H a subgraph in the adjacency order of G, SPN of G implies SPN of H."),
            Node("comap_equiv", "Relabeling", DescribeRole.Theorem,
                "The inverse image graph under a vertex equivalence is SPN whenever the original graph is SPN, by principal reindexing of copositive and SPN matrices."),
            Node("map_splitCollapse", "Contraction in split coordinates", DescribeRole.Theorem,
                "If an SPN graph on Option (Option I) contains the distinguished edge, its image under splitCollapse is SPN. Allocate each contracted incident weight to the first endpoint when that adjacency exists and otherwise to the second. A nonedge at both endpoints forces the original weight zero. The unchanged residual adjacency and the distinguished edge certify support for every regularized split lift."),
            Node("edgeSplitEquiv", "Indexing an edge and its complement", DescribeRole.Definition,
                "For distinct vertices u,v, the outer none labels u, some none labels v, and some (some i) labels a vertex distinct from both. This relabeling is a bijection."),
            Node("edgeCollapse", "Edge quotient", DescribeRole.Definition,
                "Compose the inverse of edgeSplitEquiv with splitCollapse to identify precisely u and v. The native SimpleGraph.map takes the image of the adjacency relation restricted to distinct vertices."),
            Node("edge_contraction", "Contraction of an arbitrary edge", DescribeRole.Theorem,
                "For every finite simple SPN graph G and every adjacent pair u,v, the graph obtained by the edge quotient is SPN. The native graph map removes the collapsed loop and merges duplicate adjacency witnesses. This proves the edge-contraction step of Hogben and Shaked-Monderer, SPN Graphs, ELA 35 (2019), pp.376–386, Conjecture 5.4 on p.385, DOI 10.13001/1081-3810.3747. The subdivision consequence is Conjecture 5.3 on the same page. A finite deletion/contraction or branch-set bridge is needed for the all-minors expression. The unread body of On factor-width ranks, DOI 10.1016/j.laa.2026.09.011, leaves literature-wide novelty unverified."),
            Node("scalarSchur", "Schur complement of a scalar pivot", DescribeRole.Definition,
                "For residual matrix Q, incident vector e and scalar α, each entry of the complement is Qᵢⱼ−eᵢeⱼ/α."),
            Node("scalarSchur_cop", "Negative-row elimination", DescribeRole.Theorem,
                "Assume the bordered matrix is copositive, α>0 and every incident entry eᵢ≤0. For any nonnegative residual vector y, the minimizing distinguished coordinate −eᵀy/α is nonnegative. Testing the original matrix at this vector establishes copositivity of the Schur complement. This is the scalar case of Shaked-Monderer, arXiv:1604.02172v3, Lemma 3.3(b)."),
            Node("spn_borderMatrix_of_scalarSchur", "Restoration from the complement", DescribeRole.Theorem,
                "For α>0, if the Schur complement is SPN then the bordered matrix is SPN. Extend the complement by a zero distinguished row and column, then add the PSD rank-one matrix (α,e)(α,e)ᵀ/α. The restoration implication permits every sign of e."))));
}
