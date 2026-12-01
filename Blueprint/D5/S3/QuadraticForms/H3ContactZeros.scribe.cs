using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.QuadraticForms;

internal sealed class H3ContactZerosDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/QuadraticForms/H3ContactZeros";
    private const string Digest = "Normalized branch contacts, support and selection blocks.";

    private static DocumentBlock Result(string selector, string heading, string prose, DescribeRole role) =>
        Describe.Lean(
            DescribeId.Create("h3-zeros-" + selector.ToLowerInvariant().Replace('_', '-')),
            DeclarationHandle.Create(Module + "." + selector),
            H(heading),
            StatementSource.WithoutFormula(),
            AssessedProvenance.FromRepo(),
            Blocks(Paragraph(Text(prose))),
            role);

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, Digest, "evidence-not-specified-by-formal-manifest"),
        H("Normalized zeros on three branches"),
        Blocks(
            Result("selectionWith", "Five-vertex selection",
                "For any function pick from Fin 3 to BranchVertex, the selection on Fin 5 lists " +
                "u, v, pick 0, pick 1 and pick 2 in that order.", DescribeRole.Definition),
            Result("SelectionPositiveDefinite", "Positive definite choice blocks",
                "For an arbitrary real matrix A on BranchVertex, every principal block selected " +
                "by choosing exactly xᵢ or yᵢ in each branch and adjoining both hubs is positive definite.",
                DescribeRole.Definition),
            Result("restricted_gradient", "Gradient on a full support restriction",
                "For any finite type κ, embedding e from κ into BranchVertex, real matrix A and " +
                "real vector z vanishing outside the range of e, the j-th coordinate of the " +
                "restricted matrix applied to z composed with e equals (Az) at e(j), for every j in κ. " +
                "The equality follows by restricting the finite row sum to the range of the embedding.",
                DescribeRole.Theorem),
            Result("BranchContact", "Normalized contact data",
                "For arbitrary real r and three real parameter functions c, d and t, a contact at " +
                "branch i has a nonnegative vector z with zero quadratic value for branchMatrix(r,c,d,t). " +
                "Its u coordinate is positive, its v coordinate is one, and its xᵢ and yᵢ coordinates " +
                "are positive. Write s = z(u). The active inequalities are tᵢdᵢ < cᵢs and tᵢcᵢs < dᵢ. " +
                "For each j different from i, either cⱼs < tⱼdⱼ with z(xⱼ)=0 and z(yⱼ)=dⱼ, " +
                "or dⱼ < tⱼcⱼs with z(yⱼ)=0 and z(xⱼ)=cⱼs.",
                DescribeRole.Definition),
            Result("exists_contacts", "Contacts forced by irreducibility",
                "Suppose branchMatrix(r,c,d,t) is COP and non-SPN, with positive cᵢ,dᵢ,tᵢ and " +
                "positive definite five-vertex selection blocks. Suppose every positive symmetric " +
                "off-diagonal decrement at any matching branch pair destroys copositivity. " +
                "For each branch i there exists the normalized BranchContact data at i. " +
                "The directional contact input is Dickinson–Dür–Gijben–Hildebrand, Theorem 2.6, " +
                "DOI 10.1016/j.laa.2012.10.014. Transfer of mass along a matching pair forces tᵢ<1. " +
                "Complementarity, positive definite selections and the large-support criteria " +
                "force a unique doubly positive branch and strict separation of the other branches.",
                DescribeRole.Theorem),
            Result("branchRelabel", "Branch relabeling",
                "A permutation σ of Fin 3 gives a vertex equivalence fixing u and v and taking " +
                "xᵢ to x at σ(i) and yᵢ to y at σ(i). The inverse acts with σ inverse.",
                DescribeRole.Definition),
            Result("branchMatrix_relabel", "Relabeled matrix",
                "For arbitrary real parameters r,c,d,t and a permutation σ of Fin 3, the matrix " +
                "with each of c,d,t composed with σ is the principal reindexing of the original " +
                "branch matrix by branchRelabel σ on both rows and columns.", DescribeRole.Theorem),
            Result("selection_three_PD_relabel", "Positive definiteness after relabeling",
                "For arbitrary real r,c,d,t and a permutation σ of Fin 3, if every selection " +
                "block of the original matrix is positive definite, the block indexed by " +
                "selection 3, containing both hubs and all x vertices, is positive definite " +
                "in the matrix with parameters c,d,t composed with σ.", DescribeRole.Theorem),
            Result("contactVertices_injective", "Distinct contact indices",
                "For each i in Fin 3, contactVertices i is injective on Option (Fin 5). " +
                "Its six positions are the hubs, the x vertices at indices at most i, and " +
                "the y vertices at indices at least i.", DescribeRole.Theorem),
            Result("contactVertices_range", "Exact contact support",
                "For every i in Fin 3 and every branch vertex a, a belongs to the range of " +
                "contactVertices i exactly when it is u, v, an xⱼ with j≤i, or a yⱼ with i≤j.",
                DescribeRole.Theorem),
            Result("sorted_contact_pattern", "Ordered branch coefficients",
                "Assume positive c and t, normalized contact data for every branch, and a " +
                "permutation σ whose contact hub ratios sᵢ=z at branch σ(i) evaluated at u " +
                "are strictly increasing. For every i,j with j<i the contact at σ(i) has " +
                "coordinates c at σ(j) times sᵢ on x at σ(j) and zero on y at σ(j). " +
                "For every i,j with i<j it has zero on x at σ(j) and d at σ(j) on y at σ(j).",
                DescribeRole.Theorem),
            Result("selection_blocks_independent_of_t", "Independence of matching entries",
                "For arbitrary real r,c,d,t,t′, and every selection picking xᵢ or yᵢ in each " +
                "branch, the principal selection block of branchMatrix(r,c,d,t′) equals " +
                "the corresponding block of branchMatrix(r,c,d,t). No selection contains " +
                "both vertices of any matching pair.", DescribeRole.Theorem))));
}
