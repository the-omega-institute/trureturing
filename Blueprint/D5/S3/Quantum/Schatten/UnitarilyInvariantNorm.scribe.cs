using static StrataLint.Scribe.DefinitionDsl;

namespace StrataLint.Scribe.Blueprint.D5.S3.Quantum.Schatten;

internal sealed class UnitarilyInvariantNormDocument : IScribeDocumentDefinition
{
    private const string Module = "D5/S3/Quantum/Schatten/UnitarilyInvariantNorm";
    private static LibraryNoteRef Background => LibraryNoteRef.Create("D5/L/Eigenstructure/bhatia1997matrixanalysis");

    public DocumentDefinition Create() => DocumentDefinition.Create(ScribeNode.Create(
        "Unitarily invariant norms and symmetric diagonal gauges.",
        H("Unitarily invariant norms and symmetric diagonal gauges"),
        Blocks(
            Describe.Lean(
                DescribeId.Create("zhangli-unitarilyinvariantnorm-uinorm"),
                DeclarationHandle.Create(Module + ".UINorm"),
                H("Unitarily invariant complex matrix norms"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Background),
                Blocks(Paragraph(Text("For each natural n, UINorm consists of a real-valued function N on complex n by n matrices that is nonnegative, vanishes exactly at zero, is subadditive, satisfies N(cX)=|c|N(X) for every complex scalar c, and satisfies N(UXV)=N(X) for unitary U and V."))),
                DescribeRole.Definition),
            Describe.Lean(
                DescribeId.Create("zhangli-unitarilyinvariantnorm-n-eq-singularvalues"),
                DeclarationHandle.Create(Module + ".N_eq_singularValues"),
                H("Symmetric gauge representation"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Background),
                Blocks(Paragraph(Text("For every complex square matrix X, N(X)=N(diag(s(X))), where s(X) is its nonnegative singular-value vector. Thus the real diagonal gauge γ(x)=N(diag(x)) represents N as γ(s(X)); no ordering of the singular values is required."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("zhangli-unitarilyinvariantnorm-n-conjtranspose"),
                DeclarationHandle.Create(Module + ".N_conjTranspose"),
                H("Adjoint invariance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Background),
                Blocks(Paragraph(Text("For every complex square matrix X, N(X*)=N(X). Singular-value decomposition exchanges the two unitary factors and preserves the nonnegative diagonal."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("zhangli-unitarilyinvariantnorm-n-transpose"),
                DeclarationHandle.Create(Module + ".N_transpose"),
                H("Transpose invariance"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Background),
                Blocks(Paragraph(Text("For every complex square matrix X, N(Xᵀ)=N(X), including matrices with nonreal entries. Transposing a singular-value decomposition preserves its diagonal and gives unitary factors."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("zhangli-unitarilyinvariantnorm-n-diagonal-contract"),
                DeclarationHandle.Create(Module + ".N_diagonal_contract"),
                H("Coordinate contractions"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Background),
                Blocks(Paragraph(Text("For real vectors x and c with |cᵢ|≤1 at every coordinate, N(diag(cᵢxᵢ))≤N(diag(x)). A convex combination with a diagonal sign reflection contracts one coordinate, and iteration contracts them all."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("zhangli-unitarilyinvariantnorm-n-diagonal-mono"),
                DeclarationHandle.Create(Module + ".N_diagonal_mono"),
                H("Absolute coordinate domination"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Background),
                Blocks(Paragraph(Text("For real vectors x and y satisfying |xᵢ|≤|yᵢ| at every coordinate, N(diag(x))≤N(diag(y)). Zero coordinates are permitted."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("zhangli-unitarilyinvariantnorm-n-diagonal-perm"),
                DeclarationHandle.Create(Module + ".N_diagonal_perm"),
                H("Permutation invariance of the gauge"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Background),
                Blocks(Paragraph(Text("For every real vector x and every permutation σ, N(diag(x∘σ))=N(diag(x)). Permutation conjugation preserves the norm."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("zhangli-unitarilyinvariantnorm-n-diagonal-permmatrix"),
                DeclarationHandle.Create(Module + ".N_diagonal_permMatrix"),
                H("The gauge of a permutation matching"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Background),
                Blocks(Paragraph(Text("For real diagonal weights a and b and a permutation matrix Pσ whose row i has its nonzero entry at column σ(i), N(diag(a)Pσdiag(b))=N(diag(aᵢbσ(i))). No sign assumption on the weights is needed."))),
                DescribeRole.Theorem),
            Describe.Lean(
                DescribeId.Create("zhangli-unitarilyinvariantnorm-n-diagonal-weakmajorization"),
                DeclarationHandle.Create(Module + ".N_diagonal_weakMajorization"),
                H("Fan dominance for diagonal gauges"),
                StatementSource.WithoutFormula(),
                AssessedProvenance.FromLiterature(Background),
                Blocks(Paragraph(Text("Let z and q be nonnegative real vectors, with z decreasing. If every initial sum of z is at most the corresponding initial sum of q, then N(diag(z))≤N(diag(q)). In particular, weak majorization of decreasing nonnegative vectors implies the norm inequality; the stated hypothesis does not require q to be decreasing."))),
                DescribeRole.Theorem),
            new DocumentBlock.Section(H("Singular local Rényi additivity in crossing subspaces"), Blocks(
                Paragraph(Text(
                    "The cited paper's Theorems 11 and 15 prove invertible local additivity and tensorization of"
                    + " quadratic growth at arbitrary rank. Section VI asks whether singular local minima without"
                    + " quadratic growth tensorize for 1/2<α<1. See "),
                    Ref("D5/L/HilbertOperators/yanggour2026localrenyi"), Text(
                    " and [arXiv:2612.06433v1](https://arxiv.org/abs/2612.06433v1). The crossing-subspace"
                    + " theorem has a [paper proof](https://github.com/the-omega-institute/trureturing-requests/issues/1782).")),
                Paragraph(Text(
                    "Fix 1<p=2α<2, normalized rectangular X_i=diag(D_i,0) with positive diagonal D_i, and complex"
                    + " spaces K_i=ℂX_i⊕W_i whose tangent matrices have blocks H=[0 B_i(H); C_i(H) 0]. Put"
                    + " q_i=Tr(D_i^p) and Q_i(H)=(p/2)Σ_j(d_ij^(p−2)−q_i)(‖B_i(H)_(j,:)‖HS²+‖C_i(H)_(:,j)‖HS²)."
                    + " If Q_i≥0 and C_i(H)D_i⁻¹B_i(H)≠0 for every nonzero H∈ker Q_i, then X=⊗_i X_i is a strict"
                    + " local minimum modulo phase of f_p(Y)=Σ_j σ_j(Y)^p on the Hilbert–Schmidt unit sphere of"
                    + " ⊗_i K_i.")),
                Paragraph(Text(
                    "In the chart Y=(X+Z)/√(1+‖Z‖HS²), Z∈(⊗_i K_i)∩X⊥, split Z=x+w into singleton directions H_i and mixed"
                    + " sectors w_S, |S|≥2, and let Δ(w) be the product null–null compression. Define"
                    + " q(x)=Σ_i(∏_{j≠i}q_j)Q_i(H_i), ⟨H,R_i H⟩=q_i‖H‖HS²+(2/p)Q_i(H), and"
                    + " P(w)=(p/2)Σ_|S|≥2(∏_{j∉S}q_j)⟨w_S,[(⊗_{i∈S}R_i)−(∏_{i∈S}q_i)I]w_S⟩. With fixed"
                    + " X_j in the other factors, both q and P are nonnegative. For sufficiently small Z the"
                    + " increment f_p(Y)−f_p(X) is bounded above and below by positive constants times"
                    + " q(x)+P(w)+‖x‖HS^(4α)+‖Δ(w)‖HS^(2α). Constants depend on the fixed data. A nonzero"
                    + " factor direction in ker Q_i has exact |t|^(4α) growth and fails quadratic growth.")),
                Paragraph(Text(
                    "For a nonflat example take D=diag(d_1,…,d_r)>0 with r≥2 and Σ_j d_j²=1, e=(d_1,…,d_r)ᵀ,"
                    + " and B(h)=e hᵀ, C(h)=h eᵀ for h∈ℂ^m, with arbitrary m≥1. Ordinary transpose makes this"
                    + " family complex-linear. Then Q=0 and C(h)D⁻¹B(h)=(Σ_j d_j)hhᵀ≠0 for h≠0. One explicit"
                    + " spectrum is D=diag(√3/2,1/2). For finite products of these examples, q=P=0 and Δ is"
                    + " injective on w, giving growth ‖x‖^(4α)+‖w‖^(2α). Flat spectra also qualify.")),
                Paragraph(Text(
                    "The proof separates the analytic positive singular cluster from the small cluster governed"
                    + " by S_Z=Δ(w)−Z_null,support(⊗_iD_i)⁻¹Z_support,null. One has ker P|_S=⊗_{i∈S}ker Q_i;"
                    + " the Schur hypothesis makes B_i and C_i injective on these kernels, so Δ controls ker P."
                    + " Singleton-null diagonal blocks of S_Z give coercivity of ‖x‖² after adding q(x)."
                    + " Singular-value min–max and sign symmetries then absorb the regular Taylor errors into"
                    + " the displayed scales. The source note contains the quantitative proof outline.")),
                Paragraph(Text(
                    "For channel outputs YY*, H_α(YY*)=log(f_p(Y))/(1−α), so the same local result and growth"
                    + " scales transfer through the coefficient-matrix dictionary. The general question for"
                    + " singular local minima remains open.")))),
            new DocumentBlock.Section(H("One-factor quadratic growth and local Rényi additivity"), Blocks(
                Paragraph(Text("For two local minima and 2/3≤α<1, the product remains a local minimum if its regular quadratic form is positive on all nonzero mixed directions with zero null–null compression. The product is strict modulo phase when both factors are strict. Yang–Gour's coefficient comparison supplies the mixed curvature when either factor has quadratic growth. The other factor can be an arbitrary singular local minimum with flatter growth.")),
                Paragraph(Text("The proof uses strong convexity in the small singular cluster and Hölder descent for the factor gradients in moving Schmidt coordinates. At α=2/3 the projected gradients on the null-compression kernels have a vanishing Hölder coefficient, while the small cluster supplies arbitrarily large transverse curvature near the product. This gives uniform control of the mixed derivative. [Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1782#issuecomment-7496912824)")))))));
}
