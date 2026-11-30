using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Combinatorics.Hankel.ContinuousNarayana;

internal sealed class MomentFactorizationDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Combinatorics/Hankel/ContinuousNarayana/MomentFactorization";
    private static readonly LibraryNoteRef Zeng = LibraryNoteRef.Create("D5/L/Algebra/zeng2026continuous");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeDocument.Create(
        GeneralHeader(Module, "Weighted Jacobi powers and exact Cauchy–Binet contraction for Narayana Hankel minors.",
            "symbolic-hankel-cauchy-binet-factorization"),
        H("Finite Jacobi moments and Hankel contraction"),
        Blocks(
            SourceDefinition("narayanaRho", "Continuous Narayana edge weight",
                "At original edge index h = 1 the weight is 2/(1 + θ). For h ≥ 2 it is h(h + 2θ − 1)/((h + θ − 1)(h + θ)), with h cast to a real. These are Zeng's weights in equation (3.3). The definition also accepts h = 0, which the Jacobi matrices never access as an edge."),
            SourceDefinition("narayanaTailWeights", "Jacobi tail weights",
                "At positive edge index h the tail starting at vertex r uses b(h) = ρ(θ,r + h). Its first edge has original index r + 1, as in equation (3.5)."),
            Definition("jacobiMatrix", "Jacobi matrix on Fin n",
                "For any real sequence b, the matrix on vertices 0,…,n − 1 has diagonal 1 + X, upper entry 1, and lower entry X·C(b(h)) at row h and column h − 1. All other entries vanish. The map C embeds a real as a constant polynomial."),
            Definition("heightWeight", "Weight along the edges to a height",
                "The height weight W(h) is the product of X·C(b(a)) over 1 ≤ a ≤ h."),
            Theorem("heightWeight_zero", "Height weight at zero",
                "For every b, W(0) = 1."),
            Theorem("heightWeight_succ", "Adding an edge to the product",
                "For every h, W(h + 1) = W(h)·X·C(b(h + 1))."),
            Theorem("heightWeight_eq_C_mul_X_pow", "Scalar and degree of a height weight",
                "For every h, W(h) = C(∏_{1 ≤ a ≤ h} b(a))·X^h. A zero edge weight can make the resulting monomial zero."),
            Theorem("jacobiMatrix_pow_apply_eq_zero", "Bound on upward displacement",
                "For every natural p and i,j in Fin n with i + p < j, the (i,j) entry of the pth matrix power is zero."),
            Theorem("jacobiMatrix_pow_castLE", "Truncation of a power entry",
                "For n ≤ N and i,j in Fin n, the (i,j) entry of the pth power is the same in sizes n and N when i + j + p < 2n. A walk from i to j through a vertex at height at least n requires at least 2n − i − j steps."),
            Definition("hankelMoment", "Moment from a finite power",
                "The pth moment is the (0,0) entry of the pth power on vertices 0,…,⌊p/2⌋. Every walk from zero back to zero in p steps stays within those vertices."),
            Theorem("jacobiMatrix_pow_zero_zero", "The moment in a larger truncation",
                "If ⌊p/2⌋ ≤ N, the (0,0) entry of the pth power on vertices 0,…,N equals the pth moment."),
            Theorem("jacobiMatrix_pow_mul_weights", "Weighted transpose of a Jacobi power",
                "With Δ the diagonal of the height weights on Fin n, J_n^p·Δ = Δ·(J_n^p)ᵀ for all n,p and arbitrary b. The one-step identity follows from the height weight recurrence, so the proof needs no division even when an edge weight is zero."),
            Theorem("jacobiMatrix_pow_to_zero", "Reverse an output entry",
                "For every j in Fin (n + 1), (J_{n+1}^p)[j,0] = W(j)·(J_{n+1}^p)[0,j]."),
            Definition("outputMatrix", "Finite output matrix",
                "On the common index range 0,…,n, O_n[i,h] = (J_{n+1}^i)[0,h]."),
            Definition("hankelMatrix", "Finite Hankel matrix",
                "On the same range the entry H_n[i,j] is the moment of order i + j."),
            SourceTheorem("hankelMatrix_factorization", "Hankel matrix factorization",
                "For all b and n, H_n = O_n·Δ·O_nᵀ. The common truncation contains all vertices needed for moments of order i + j ≤ 2n. The factorization is the finite form of Zeng's Proposition 2.4, equation (2.8)."),
            Theorem("hankelMinor_cauchyBinet", "Contraction over common heights",
                "For any injective row and column tuples R,C from Fin k into Fin (n + 1), sum over k-element height sets K in {0,…,n}. Each summand is (∏_{h∈K} W(h))·det O_n[R,K]·det O_n[C,K]. " +
                "Use the given order of R and C and increasing order on K in both determinants. Applying cauchyBinet from CompoundMatrices proves that the sum equals the Hankel minor, as in equation (4.3) for increasing endpoints."),
            Theorem("outputMinor_eq_zero_of_above", "A height above all selected rows",
                "For maps R,K from Fin k into Fin (n + 1), if K(a) exceeds every R(i) for some a in Fin k, column a of the selected output matrix vanishes and its determinant is zero."),
            Theorem("hankelMinor_cauchyBinet_of_bounds", "Bounded common height sets",
                "For injective endpoint tuples in any order, if every selected row is at most u and every selected column is at most v, restrict the contraction to k-element subsets of {0,…,n} whose heights are all at most min(u,v)."),
            Theorem("coeff_hankelMinor_cauchyBinet", "Degree in the height contraction",
                "For the unrestricted contraction and any natural degree d, put s = ∑_{h∈K} h for each height set K. If s ≤ d, multiply the scalar product ∏_{h∈K}∏_{a=1}^h b(a) by the degree-(d − s) coefficient of det O_n[R,K]·det O_n[C,K]. If s > d, that summand is zero."))));

    private static DocumentBlock Definition(string declaration, string title, string statement) =>
        DescribeDeclaration(declaration, title, statement, DescribeRole.Definition, AssessedProvenance.FromRepo(Zeng));

    private static DocumentBlock Theorem(string declaration, string title, string statement) =>
        DescribeDeclaration(declaration, title, statement, DescribeRole.Theorem, AssessedProvenance.FromRepo(Zeng));

    private static DocumentBlock SourceDefinition(string declaration, string title, string statement) =>
        DescribeDeclaration(declaration, title, statement, DescribeRole.Definition, AssessedProvenance.FromLiterature(Zeng));

    private static DocumentBlock SourceTheorem(string declaration, string title, string statement) =>
        DescribeDeclaration(declaration, title, statement, DescribeRole.Theorem, AssessedProvenance.FromLiterature(Zeng));

    private static DocumentBlock DescribeDeclaration(string declaration, string title, string statement,
        DescribeRole role, AssessedProvenance provenance) =>
        Describe.Lean(DescribeId.Create("continuous-narayana-moment-" + declaration.Replace('_', '-').Replace('.', '-').ToLowerInvariant()),
            DeclarationHandle.Create(Module + "." + declaration), H(title), StatementSource.WithoutFormula(),
            provenance, Blocks(Paragraph(Text(statement))), role);
}
