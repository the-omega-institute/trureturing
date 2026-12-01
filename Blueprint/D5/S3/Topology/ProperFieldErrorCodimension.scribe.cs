using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Topology;

internal sealed class ProperFieldErrorCodimensionDocument : IScribeDocumentDefinition
{
    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Finite common-error limit criterion for algebraic codimension over proper normed fields.",
        H("Finite common-error codimension over a proper normed field"),
        Blocks(
            Paragraph(Text("Let K be any normed field with ProperSpace K, N any natural number, F a normed K-vector space, and M an algebraic K-linear subspace of F. For every n, let X_n be a normed K-vector space, Y_n an algebraic K-vector space, and T_n:X_n→Y_n, I_n:F→Y_n and G_n:(Fin N→K)→Y_n linear. The family G_n is fixed independently of f.")),
            Describe.Lean(DescribeId.Create("proper-field-codimension"),
                DeclarationHandle.Create("D5/S3/Topology/ProperFieldErrorCodimension.finite_error_codimension"),
                H("The common error dimension bounds the algebraic quotient"),
                StatementSource.WithoutFormula(), AssessedProvenance.FromRepo(
                    LibraryNoteRef.Create("D5/L/Topology/chenli2026finiteness")),
                Blocks(
                    Paragraph(Text("Assume that for each f there are u_f(n), c_f(n) and one nonnegative real B_f such that ‖u_f(n)‖≤B_f and T_n(u_f(n))=I_n(f)+G_n(c_f(n)) for every n. Assume also that for every strictly increasing φ, every f_j converging in norm to f, and every x_j in X_(φ(j)) bounded by one nonnegative real B and satisfying T_(φ(j))(x_j)=I_(φ(j))(f_j), the limit f belongs to M. Then F/M is finite dimensional over K and finrank_K(F/M)≤N.")),
                    Paragraph(Text("For N+1 data vectors, their coefficient vectors define a linear map K^(N+1)→K^N at each n. Its nonzero kernel vector is normalized by the inverse of a coordinate attaining its finite maximum norm. The resulting unit vectors have a convergent subsequence in the compact unit sphere of the finite scalar power. Their bounded combinations of solution vectors have bound Σ B_i. Linearity of the same G_n cancels the errors exactly, so the limit criterion puts the nonzero limiting relation in M. Quotient lifting and the existing cardinal-rank and finite-dimension APIs yield both conclusions."))),
                DescribeRole.Theorem),
            Paragraph(Text("Properness is an explicit scalar hypothesis. The result assumes no real scalar action, nontrivial norm, infinitude, Archimedean property, completeness of F or X_n, topology on Y_n, continuity of any map, closedness of M, coefficient bound, or bound uniform over all f. N=0 and zero spaces are included. Only algebraic codimension is concluded.")),
            Paragraph(Text("The complex specialization recovers the algebraic conclusion of Chen and Li, arXiv:2611.33696v1, Theorems 3.2 and 1.4. The proper-field extension uses scalar-coordinate normalization and compactness of finite products. This is a formal extension of the stated algebraic argument; it makes no literature novelty, closed-range or PDE assertion.")),
            Paragraph(Text("For the continuum complex application, ε ranges over the full interval (0,1]. Let E be an algebraic complex vector space, A:E→F linear, and M=range A. Each domain D_ε is a linear subspace of a normed ambient space with its inherited ambient norm. Uniform-in-ε witnesses for each f and the criterion for every strictly decreasing ε_j tending to zero, varying convergent f_j and uniformly ambient-norm-bounded exact solutions imply the hypotheses by ε_n=1/(n+1). Every strictly increasing φ preserves strict decrease and convergence after composition. Thus both quotient conclusions apply with the original domain norm and no additional graph norm.")),
            Paragraph(Text("The numerical bound is attained for every proper normed field K and every N: take F=K^N, M=0, zero source X_n, Y_n=F, T_n=0 and I_n=G_n=id. Choose u=0, c=-f and B_f=0. Exact equations force each varying f_j=0, and uniqueness of limits gives f=0. The quotient has dimension exactly N, including N=0. Real and complex scalars instantiate this same result.")))));
}
