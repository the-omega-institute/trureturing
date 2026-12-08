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
                    + " theorem has a [paper proof](https://github.com/the-omega-institute/trureturing-requests/issues/1782)."
                    )),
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
                    + " scales transfer through the coefficient-matrix dictionary. The general case where neither"
                    + " factor has quadratic growth remains unresolved beyond the special cases described here.")))),
            new DocumentBlock.Section(H("A pure-output factor preserves local minimality at every order"), Blocks(
                Paragraph(Text(
                    "Paper theorem (independently reviewed). Let K_i be finite-dimensional complex-linear rectangular matrix"
                    + " spaces, with Hilbert–Schmidt unit X_i∈K_i and rank X_1=1. For each fixed order 0<α<∞, if X_2 is a local"
                    + " minimum of H_α(XX*) on the unit sphere of K_2, then X_1⊗X_2 is a local minimum at the same order on the unit"
                    + " sphere of K_1⊗K_2. At α=1 use von Neumann entropy. The same statement holds for min-entropy H_∞(ρ)=−log"
                    + " λ_max(ρ). Neither factor needs quadratic growth. [Independently reviewed proof and formalization"
                    + " target](https://github.com/the-omega-institute/trureturing-requests/issues/1782#issuecomment-7499558908)")),
                Paragraph(Text(
                    "If X_2 is strict modulo phase, there is a neighborhood N of X_1⊗X_2 in the unit sphere of K_1⊗K_2 whose exact"
                    + " equality locus is {Ψ∈N : H_α(ΨΨ*)=H_α(X_2X_2*)}={Y⊗X_2∈N : Y∈K_1, ‖Y‖HS=1, rank Y=1}. This includes α=1 and"
                    + " α=∞. Consequently, with a strict partner X_2, the product is strict modulo phase if and only if X_1 is"
                    + " isolated modulo phase among the nearby rank-one unit matrices in K_1.")),
                Paragraph(Text(
                    "Represent matrices as vectors in output and environment registers A_i⊗E_i and write X_1=a_0⊗e_0 with both"
                    + " vectors unit. Fourier transforms of orthonormal bases containing a_0 and e_0 give bases (a_k) and (e_j) with"
                    + " squared overlaps 1/d_A and 1/d_E, where d_A=dim A_1 and d_E=dim E_1; this includes dimension one. For unit Ψ"
                    + " near X_1⊗X_2, set Ψ_j=(⟨e_j|⊗I)Ψ∈A_1⊗K_2 and Ψ_jk=(⟨a_k|⊗I)Ψ_j∈K_2. These are contractions only in the first"
                    + " factor, so every doubly conditioned slice stays in the partner space K_2.")),
                Paragraph(Text(
                    "The positive squared overlaps preserve locality: at the product each Ψ_jk is a scalar multiple of X_2 of norm"
                    + " c=1/√(d_A d_E). If ε=‖Ψ−X_1⊗X_2‖HS<c, each slice changes by at most ε and has norm at least c−ε>0. Its"
                    + " normalization lies within 2ε/c=2√(d_A d_E)ε of the corresponding phase multiple of X_2. Given a local-minimum"
                    + " radius δ around the phase orbit of X_2, choose ε<min{c,δc/2}. All normalized slices then lie in that"
                    + " neighborhood simultaneously, and every mixture weight below is positive.")),
                Paragraph(Text(
                    "For a nonzero pure vector u let ρ_S(u) denote its normalized marginal on S. Put ρ=ρ_{A_1A_2}(Ψ), λ_j=‖Ψ_j‖²"
                    + " and μ_{k|j}=‖Ψ_jk‖²/λ_j. Partial trace gives ρ=Σ_j λ_j ρ_{A_1A_2}(Ψ_j) and ρ_{E_2}(Ψ_j)=Σ_k"
                    + " μ_{k|j}ρ_{E_2}(Ψ_jk), with Σ_j λ_j=Σ_k μ_{k|j}=1. The complementary marginals of each pure slice share their"
                    + " nonzero eigenvalues: exchange A_1A_2 with E_2 for Ψ_j, and E_2 with A_2 for Ψ_jk.")),
                Paragraph(Text(
                    "Use the concave spectral functional Φ(ρ)=Tr ρ^α for 0<α<1, Φ(ρ)=−Tr(ρ log ρ) at α=1, Φ(ρ)=−Tr ρ^α for 1<α<∞,"
                    + " and Φ(ρ)=−λ_max(ρ) at α=∞. Each is insensitive to extra zero eigenvalues and is a strictly increasing function"
                    + " of the chosen entropy. Concavity on the two finite mixtures and the complementary-marginal identities yield"
                    + " Φ(ρ)≥Σ_jk ‖Ψ_jk‖² Φ(ρ_{A_2}(Ψ_jk))≥Φ(X_2X_2*), using local minimality at every normalized slice. Since X_1 is"
                    + " rank one, the value at the base product is Φ(X_2X_2*), proving local minimality.")),
                Paragraph(Text(
                    "If X_2 is strict modulo phase and the product entropy has equality, the positively weighted slice values must"
                    + " all equal the value at X_2. Hence every Ψ_jk is a scalar multiple of X_2. Recombining the slices gives"
                    + " Ψ=Y⊗X_2; contraction against the unit vector X_2 gives Y∈K_1 and ‖Y‖HS=1. Entropy additivity at this product"
                    + " makes equality equivalent to H_α(YY*)=0, which for every stated order is equivalent to rank Y=1. Conversely"
                    + " every such nearby product has equality, proving the exact locus and the strictness criterion.")),
                Paragraph(Text(
                    "The formalization target uses finite orthogonal expansions for partial trace, complementary marginals of pure"
                    + " states, and concavity on two finite mixtures; it avoids differentiability at zero singular values. This"
                    + " settles the rank-one case of Yang–Gour's source question. The higher-rank case in which both ranks exceed one"
                    + " and neither factor has quadratic growth remains open beyond the separate sufficient cases described here.")))),
            new DocumentBlock.Section(H("Mixed-form sufficient criterion for 2/3≤α<1"), Blocks(
                Paragraph(Text("For two local minima and 2/3≤α<1, the product remains a local minimum if its regular quadratic form is positive on all nonzero mixed directions with zero null–null compression. The product is strict modulo phase when both factors are strict. Yang–Gour's coefficient comparison supplies the mixed curvature when either factor has quadratic growth. The other factor can be an arbitrary singular local minimum with flatter growth. The mixed-form criterion itself requires neither factor to have quadratic growth and remains a separate sufficient case.")),
                Paragraph(Text("The proof uses strong convexity in the small singular cluster and Hölder descent for the factor gradients in moving Schmidt coordinates. At α=2/3 the projected gradients on the null-compression kernels have a vanishing Hölder coefficient, while the small cluster supplies arbitrarily large transverse curvature near the product. This gives uniform control of the mixed derivative. [Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1782#issuecomment-7496912824)")))),
            new DocumentBlock.Section(H("One-factor quadratic growth for every 1/2<α<1"), Blocks(
                Paragraph(Text(
                    "A [shorter independently derived fixed-factor proof](https://github.com/the-omega-institute/trureturing-requests/issues/1782#issuecomment-7499134951) gives the same one-factor theorem.")),
                Paragraph(Text(
                    "Paper theorem. Fix 1<p=2α<2. Let X_i be Hilbert–Schmidt unit local minima of f_p(T)=Tr|T|^p"
                    + " on the unit spheres of finite-dimensional complex-linear rectangular matrix spaces K_i, and"
                    + " put q_i=f_p(X_i). Projective quadratic growth at X_i means f_p(Y)−q_i≥c dist_HS(Y,𝕋X_i)²"
                    + " for some c>0 and all unit Y∈K_i sufficiently close to 𝕋X_i={λX_i:|λ|=1}. If either factor"
                    + " has this growth, then X_1⊗X_2 is a local minimum on the unit sphere of K_1⊗K_2 at arbitrary"
                    + " rank. If both factors are strict modulo phase, so is the product. The partner may have"
                    + " growth flatter than quadratic.")),
                Paragraph(Text(
                    "By [Yang–Gour, Theorem 15](https://arxiv.org/pdf/2612.06433v1), group all quadratic-growth"
                    + " factors into one quadratic-growth factor and apply the two-factor theorem to the possible"
                    + " remaining factor. Thus any finite number of local minima tensorize when all but at most"
                    + " one have quadratic growth. The product is strict modulo phase if every factor is strict."
                    + " [Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1782#issuecomment-7499025404)")),
                Paragraph(Text(
                    "Assume factor 1 has quadratic growth. All norms below are Hilbert–Schmidt unless marked"
                    + " otherwise, and pairings are real Hilbert–Schmidt pairings. In moving Schmidt coordinates"
                    + " write a nearby unit matrix as (U⊗V+W)/√(1+‖W‖²), with U,V unit and"
                    + " W∈(K_1∩U^⊥)⊗(K_2∩V^⊥). Set F=f_p(U)f_p(V), δ_1=f_p(U)−q_1 and δ_2=f_p(V)−q_2."
                    + " Split the factor singular clusters as U=A_1⊕B_1 and V=A_2⊕B_2, with invertible large"
                    + " blocks A_i and B_i→0. Let B=B(U,V,W) be the product small singular block in smooth"
                    + " frames, B_0=B(U,V,0), and E=B−B_0=L_{U,V}W+O(‖W‖²), with L_{U,V} the product small"
                    + " row and column compression at W=0. For an SVD T=U_T diag(σ_j(T))V_T*, put"
                    + " J(T)=U_T diag(σ_j(T)^(p−1))V_T* and D_p(B,B_0)=f_p(B)−f_p(B_0)−p⟨J(B_0),B−B_0⟩.")),
                Paragraph(Text(
                    "Yang–Gour's coefficient comparison, Lemmas 7, 13 and 14 and the argument of Theorem 15"
                    + " give positive regular curvature on mixed directions in ker L at the base. Strong convexity"
                    + " of the small cluster absorbs the negative compression term while retaining half the"
                    + " Bregman divergence: f_p(U⊗V+W)−F(1+‖W‖²)^(p/2)≥p⟨J(U)⊗J(V),W⟩+κ‖W‖²"
                    + " +(1/2)D_p(B,B_0) uniformly near the base, for some κ>0.")),
                Paragraph(Text(
                    "Let G_2 be the orthogonal projection of J(V) onto K_2∩V^⊥, so ‖G_2‖=o(1). Pinch the"
                    + " product small block to (small factor 1⊗all factor 2)⊕(large factor 1⊗small factor 2)."
                    + " Since (B_0)_11=B_1⊗V and both the base and its gradient are block diagonal, convexity"
                    + " gives D_p(B,B_0)≥D_p(B_11,B_1⊗V), including rectangular blocks. At scale b=‖B_1‖,"
                    + " the Fenchel estimate (1/2)D_p(T,T_0)+⟨S,T−T_0⟩≥−C'ε²b^p holds for ‖T_0‖≤Cb,"
                    + " ‖S‖≤ε b^(p−1) and 0≤ε≤1. If b=0 then S=0. For b>0, rescale by b and use the locally"
                    + " Lipschitz gradient of the conjugate of f_p/2, a constant multiple of the Schatten p'-power"
                    + " with p'=p/(p−1)>2. Take T=B_11, T_0=B_1⊗V and S=pJ(B_1)⊗G_2.")),
                Paragraph(Text(
                    "The large-block mixed derivative costs at most (κ/4)‖W‖²+o(1)δ_1 by quadratic growth."
                    + " Replacing (L_{U,V}W)_11 by E_11 costs an absorbable O(b^(p−1)‖G_2‖‖W‖²). The retained"
                    + " divergence bounds the remaining small-block cost by C‖G_2‖²b^p=o(1)δ_1, since the large"
                    + " factor-1 objective has a stationary smooth restriction and quadratic growth gives b^p≤Cδ_1."
                    + " After normalization, absorb this error into F−q_1q_2=q_2δ_1+q_1δ_2+δ_1δ_2, leaving a"
                    + " positive multiple of ‖W‖². This proves local minimality and the stated strictness for every"
                    + " 1<p<2. The coefficient-matrix dictionary transfers the result to arbitrary finite-dimensional"
                    + " channel pairs throughout 1/2<α<1.")))))));
}
