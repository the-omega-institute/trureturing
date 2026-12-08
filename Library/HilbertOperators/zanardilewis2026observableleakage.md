---
bibkey: zanardilewis2026observableleakage
authors: Paolo Zanardi; J. Karson Lewis
year: 2026
title: "Leakage between quantum observable algebras"
doi: null
url: https://arxiv.org/abs/2612.07803v1
claim: "For f_A(U) = K(A, U A U*), Proposition 2 bounds the maximum over the full unitary orbit by 1 - max{dim A, dim A'}/D^2. Equality holds exactly when the smaller-dimensional member of (A, A') admits a quasi-orthogonal unitary conjugate of itself; either member may be used when the dimensions coincide. The general classification of attaining types and the general orbit maximum are left open."
strata_touched:
  - D5/S3/Quantum/Information/AlgebraOTOCLongTimeMinimum
license: citation-only
triage: anchor
---

# Leakage between quantum observable algebras

Paolo Zanardi and J. Karson Lewis, arXiv:2612.07803v1 (2026).

## Source locator and proof scope

- Source: https://arxiv.org/abs/2612.07803v1. The conditional expectation is `eq:CE`, canonical generators and leakage are `eq:kbasis` and `eq:Kcomm`, the unitary-orbit convention and commutant duality are `eq:fdef` and `eq:dual`, and Proposition 2 (`prop:extTau`) gives the orbit bound and saturation criterion. The Discussion asks for the general classification and orbit maximum.
- The coupled Choi bound, common-divisor construction, five-dimensional obstruction, reciprocal-sector maximum and scalar-sector families below have independently reviewed paper proofs and registered Lean targets. [Proofs and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1785)
- Repository context: [the long-time algebra OTOC minimum](../../Blueprint/D5/S3/Quantum/Information/AlgebraOTOCLongTimeMinimum.md) supplies the existing sector convention and projections. The orbit problem below varies U over U(D) and imposes no Hamiltonian or non-resonance condition.

## Orbit setup

Write A = ⊕_i I_(m_i) ⊗ M_(n_i), where m_i is the multiplicity, n_i is the logical factor dimension and D = Σ_i m_i n_i. All sector dimensions are positive integers, and all traces and partial traces are unnormalized. Set f_A(U) = K(A, UAU*) and L_A = max_{U ∈ U(D)} f_A(U). This optimization is over the full unitary orbit and requires no Hamiltonian.

## Orbit bound and coupled Choi traces

Zanardi and Lewis give the bound L_A ≤ 1 − max{dim A, dim A′}/D² in Proposition 2. Equality holds exactly when the smaller-dimensional member of (A, A′) has a quasi-orthogonal unitary conjugate. Quasi-orthogonality means that conditional expectation onto the original algebra restricts on its conjugate to X ↦ Tr(X)I_D/D. [Source](https://arxiv.org/abs/2612.07803v1)

For the block U_ij from sector j to sector i, define T_ij(B) = Tr_(m_i)[U_ij(I_(m_j) ⊗ B)U_ij*]. Its unnormalized Choi matrix J_ij has trace t_ij = ‖U_ij‖HS² and rank at most r_ij = min(m_i m_j, n_i n_j). The retained-weight identity is D[1 − f_A(U)] = Σ_ij ‖J_ij‖HS²/(m_i n_j). Since t_ij ≥ 0, Σ_j t_ij = m_i n_i and Σ_i t_ij = m_j n_j, the coupled trace bound is D(1 − L_A) ≥ min_t Σ_ij t_ij²/(m_i n_j r_ij), with these row and column constraints. In Choi coordinates, the block Gram criterion of Kim et al. requires J_ij = (m_i m_j/D)I_(n_i n_j) for every pair for a quasi-orthogonal conjugate of A. This forces m_i ≥ n_i for every sector. [Kim et al., Theorem 4.4](https://arxiv.org/abs/2504.18741v1)

Explicitly, J_ij = Σ_pq E_pq ⊗ T_ij(E_pq). Expanding the squares and using the column trace margins gives the exact identity

$$
1-\frac{\dim A'}{D^2}-f_A(U)
=\frac1D\sum_{i,j}\frac{\left\|J_{ij}-\frac{m_i m_j}{D}I_{n_i n_j}\right\|_{\mathrm{HS}}^2}{m_i n_j}.
$$

Thus, when dim A ≤ dim A′, saturation is equivalent to simultaneous equality with these scalar targets in every Choi block. The asymmetric weights m_i n_j are those of the source's canonical generators I_(m_j) ⊗ E_pq/√n_j.

## A common-divisor construction

If every m_i has a common divisor h ≥ max_i n_i, write m_i = h k_i and N = Σ_i k_i n_i. Identify the space with C^h ⊗ C^N, apply a clock controlled by the input logical index, the normalized Fourier matrix F_N on the second factor, then a shift controlled by the output logical index. In each sector pair, distinct Weyl labels make the realigned columns orthogonal with common squared norm k_i k_j h/N = m_i m_j/D. Thus all required Choi matrices are realized simultaneously and the dimension bound is attained. This includes a single sector with m ≥ n and a common multiplicity at least max_i n_i. The construction uses the controlled Weyl and Fourier method. [Petz, Theorem 4 and Example 5](https://arxiv.org/abs/quant-ph/0610189)

## A five-dimensional obstruction and an attainable witness

For A = (I_2 ⊗ M_2) ⊕ C on C^5, every sector satisfies m_i ≥ n_i and the orbit maximum is strictly below 4/5. At putative saturation, the scalar block has modulus 1/√5 and the normalized boundary vectors are maximally entangled. Local basis changes align them with one Bell vector. Unitarity makes the 4-by-4 block scalar on that vector and unitary on its complement. Local rotations and a two-sided real orthogonal decomposition reduce it to Pauli-vector eigenvalues λ_0, λ_1, λ_2, λ_3 with |λ_0| = 1/√5 and |λ_1| = |λ_2| = |λ_3| = 1. Flatness of their four-character Fourier transform forces |Re(λ_i conjugate(λ_j))| ≤ 1/√5 for distinct i,j ∈ {1,2,3}. Their real Gram matrix has rank at most two and squared Frobenius norm at least 9/2, while these bounds give at most 21/5. This contradiction and compactness give the strict orbit gap.

An exact attainable leakage value is 1 − (21 − 8r − 6r² + 25r⁴)/80 ≈ 0.78693409, where r is the unique positive root of 25r³ − 3r − 2 = 0. Use eigenvalues 1, i, −i on the three remaining Pauli vectors, and the real orthogonal block [[r, √(1 − r²)], [√(1 − r²), −r]] on the Bell vector and scalar sector. Substitution in the retained-weight identity gives this lower bound for L_A. A two-qubit operator Schmidt inequality gives the upper bound 4/5 − 4κ/[5(25 + 4κ)] ≈ 0.79465636 with κ = 3 − 2√2. The exact maximum for this type remains open. [Quantitative upper bound](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7503521647)

## The reciprocal-sector orbit maximum

For k copies each of the sector types (p,q) and (q,p), with integers k ≥ 1 and 1 ≤ p ≤ q, D = 2kpq and the exact maximum is L_A = 1 − (p² + q²)/[kp²(p² + 3q²)]. In particular, (2,3),(3,2) on C^12 gives 111/124. The dimension bound is attained exactly when p = q.

The coupled trace problem reduces to minimizing 2(q/p)x² + (q/p + p/q)(1 − x)² on [0,1], with minimizer x = (p² + q²)/(p² + 3q²). Let S swap C^q ⊗ C^p with C^p ⊗ C^q, and choose W on C^q ⊗ C^p by the controlled-clock, Fourier and controlled-shift construction, with realigned Gram matrix (q/p)I. The two-sector unitary has diagonal blocks √x SWS* and √x W*, and off-diagonal blocks √(1 − x)S and −√(1 − x)S*. Its four Choi matrices have flat nonzero spectra at maximal rank and attain the trace bound. A Fourier matrix on the k-copy index spreads the traces uniformly while preserving equality. The general classification of orbit saturation and the general orbit maximum remain open.

## Exact maxima with a scalar sector

Let A = (I_m ⊗ M_n) ⊕ C I_b, with positive integers m,n,b, and put a = mn and D = a+b. The following are full-unitary-orbit paper proofs in the trace and generator conventions above. [Independently reviewed proofs and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7504055940)

### A scalar sector of dimension b ≥ mn

Set L = nb(1+m²)+m³(n²+1) and x_+ = max(x,0). For b ≥ mn the exact maximum is

$$
L_A=1-\frac{m^2+b^2}{D^2}
-\frac{m^3(n^2+1)(n^2-m^2)_+}{D^2L}.
$$

Here dim A = n²+1 ≤ m²+b² = dim A′, so the dimension bound is attained exactly when m ≥ n. There is no divisibility restriction on b.

To obtain a bound for every unitary, put r = min(m,n) and s = t_11/a. The trace margins force

$$
(t_{11},t_{12},t_{21},t_{22})
=(as,\ a(1-s),\ a(1-s),\ b-a+as),\qquad 0\le s\le1.
$$

The four Choi rank caps are r²,n,n,1, with the cross caps following from mb ≥ n. For a positive matrix of trace t and rank at most k, Tr(J²) ≥ t²/k, with equality at positive t exactly for rank k and equal nonzero eigenvalues. The retained-weight identity therefore gives f_A(U) ≤ 1−R(s)/D, where

$$
R(s)=\frac{a}{r^2}s^2+\left(a+\frac{m^2}{b}\right)(1-s)^2
+\frac{(b-a+as)^2}{b}.
$$

For n ≥ m, completing the square gives

$$
R(s)=\frac{m^2+b^2}{D}
+\frac{m^3(n^2+1)(n^2-m^2)}{DL}
+\frac{L}{mb}(s-s_*)^2,\qquad
s_*=\frac{m^3(n^2+1)}{L}.
$$

For m ≥ n, the same quadratic has minimum (m²+b²)/D at s_0 = a/D and quadratic coefficient m/n+mn+m²(n²+1)/b. Both minimizing values lie strictly between zero and one, and the formulas agree at m=n.

For simultaneous attainment, split C^b = C^a ⊕ C^(b−a) and use

$$
U_s=\begin{pmatrix}
\sqrt{s}\,V&\sqrt{1-s}\,V&0\\
-\sqrt{1-s}\,I_a&\sqrt{s}\,I_a&0\\
0&0&I_{b-a}
\end{pmatrix}.
$$

This is a unitary sector rotation, with the last summand omitted when b=a. Define (F_d)_jk = exp(2πi jk/d)/√d, X_d e_j = e_(j+1 mod d) and Z_d e_j = exp(2πi j/d)e_j. For n ≥ m choose the m-by-m array of n-by-n blocks V_αβ = (F_m)_αβ X_n^α Z_n^β, with 0 ≤ α,β < m. It factors as controlled X, F_m ⊗ I_n, controlled Z. Its m² blocks are Hilbert–Schmidt orthogonal with squared norm n/m, so J(T_V) has m² nonzero eigenvalues n/m. At s=s_* this gives

$$
\operatorname{spec}_{\ne0}(J_{11})=\{s_*n/m\}^{m^2},\qquad
J_{12}=J_{21}=m(1-s_*)I_n,\qquad J_{22}=b-a+as_*.
$$

For m ≥ n, first use system-first coordinates and the n-by-n array of m-by-m blocks V′_pq = (F_n)_pq X_m^p Z_m^q, with 0 ≤ p,q < n, then permute to multiplicity-first coordinates. The same unitary factorization and orthogonality give J(T_V) = (m/n)I_(n²). At s=a/D the rotation realizes all four scalar targets displayed below.

$$
J_{11}=\frac{m^2}{D}I_{n^2},\qquad
J_{12}=J_{21}=\frac{mb}{D}I_n,\qquad J_{22}=\frac{b^2}{D}.
$$

In both regimes the cross blocks follow from partial traces of the identity, and all four purity inequalities are attained by the same U_s. This proves the asserted maximum over all U(D).

There is also an exact nonnegative remainder for every unitary in this b ≥ mn family. Define

$$
E_{11}=\operatorname{Tr}(J_{11}^2)-\frac{t_{11}^2}{r^2},\qquad
E_{12}=\operatorname{Tr}(J_{12}^2)-\frac{t_{12}^2}{n},\qquad
E_{21}=\operatorname{Tr}(J_{21}^2)-\frac{t_{21}^2}{n},
$$
$$
P(U)=\frac1D\left(\frac{E_{11}}{mn}+\frac{E_{12}}m+\frac{E_{21}}{bn}\right)\ge0,\qquad
C=\frac{a}{r^2}+a+\frac{m^2(n^2+1)}b.
$$

The scalar block has no purity remainder. Keeping the other three remainders gives D[1−f_A(U)] = R(s)+DP(U), hence

$$
L_A-f_A(U)=\frac{C}{D}(s-s_0)^2+P(U),\qquad
s_0=\begin{cases}s_*&n\ge m,\\a/D&m\ge n.\end{cases}
$$

For n ≥ m, C = L/(mb). Consequently every maximizer, and only a maximizer, has s=s_0 and E_11=E_12=E_21=0. Equivalently J_11 has rank r² and equal nonzero eigenvalues as_0/r², J_12=J_21=m(1−s_0)I_n, and J_22=b−a+as_0. This characterizes the Choi data of all maximizers, without parametrizing all maximizing unitaries.

For m=1, the maximum simplifies to 4n²b/[(n+b)(n²+2nb+1)], with s_*=(n²+1)/(n²+2nb+1) and gap (n⁴−1)/[(n+b)²(n²+2nb+1)]. This is precisely the b ≥ n range of Zanardi–Lewis Proposition 3 (equations (37)–(39)); that proposition also handles b<n in the unamplified case. For n=1 the algebra is abelian and dimension-bound saturation is already covered by their Proposition 2. [Primary source](https://arxiv.org/abs/2612.07803v1)

For example, (m,n,b)=(1,2,2) gives L_A=8/13, (2,3,6) gives L_A=12/17 with gap 5/306, and (3,2,7) gives L_A=111/169 with zero gap.

### The square qubit sector, including b=2 and b=3

For A_b = (I_2 ⊗ M_2) ⊕ C I_b, the dimension bound is attained exactly for b ≥ 2, and then

$$
L_{A_b}=1-\frac{4+b^2}{(4+b)^2}.
$$

Here is an explicit construction for the two cases b<4. Put D=4+b, r=√(b/D), and e_μ=vec(σ_μ)/√2 for σ=(I,X,Y,Z). Take T=Σ_μ λ_μ |e_μ⟩⟨e_μ| on C^2 ⊗ C^2. Pair b of these Bell modes with an orthonormal basis of the scalar sector, choosing |λ_μ|=r on the paired modes and modulus one on the others. On each paired two-dimensional space use

$$
\begin{pmatrix}\lambda_\mu&\sqrt{1-r^2}\\
\sqrt{1-r^2}&-\overline{\lambda_\mu}\end{pmatrix}.
$$

The two rows have norm one and zero inner product, so the direct sum with the unpaired phases is a unitary U with U_11=T. Normalize the Klein-four Fourier matrix by

$$
H=\frac12\begin{pmatrix}
1&1&1&1\\1&1&-1&-1\\1&-1&1&-1\\1&-1&-1&1
\end{pmatrix}.
$$

The realignment R(T) = (1/2)Σ_μ λ_μ σ_μ ⊗ conjugate(σ_μ) has eigenvalues Hλ, up to ordering, since the Pauli tensors give the Klein-group characters. Thus its squared singular values, and hence the eigenvalues of J_11, are |(Hλ)_ν|². For b=2 pair the last two modes and take λ=(1,i,r,−ir), with r²=1/3. Directly,

$$
H\lambda=\frac12\big((1+r)+i(1-r),\ (1-r)+i(1+r),\quad
(1+r)-i(1-r),\ (1-r)-i(1+r)\big),
$$

whose squared moduli are all (1+r²)/2=2/3=4/D. For b=3 pair the last three modes, take z=(−√3+2i)/√7 and λ=(1,rz,rz,rz), with r²=3/7 and Re(z)=−r. Then

$$
H\lambda=\frac17\big(-1+3i\sqrt3,\ 5-i\sqrt3,\ 5-i\sqrt3,\ 5-i\sqrt3\big),
$$

whose squared moduli are all 4/7=4/D. Both reduced density matrices of every Bell mode are I_2/2. Therefore, for each of these two constructions, the four Choi matrices equal their scalar targets simultaneously.

$$
J_{11}=\frac4D I_4,\qquad
J_{12}=J_{21}=\frac{b(1-r^2)}2 I_2=\frac{2b}{D}I_2,\qquad
J_{22}=br^2=\frac{b^2}{D}.
$$

For b ≥ 4 the sector rotation above with V the factor swap on C^2 ⊗ C^2 and s=4/D gives J(T_V)=I_4. The corresponding Choi data are J_11=(4/D)I_4, J_12=J_21=2(1−s)I_2=(2b/D)I_2 and J_22=b−4+4s=b²/D. Since dim A_b=5 ≤ 4+b²=dim A_b′, the exact deficit identity proves saturation for all b ≥ 2. In particular L_(A_2)=7/9 and L_(A_3)=36/49.

For b=1 the five-dimensional example gives a strict gap below 4/5 and provides a counterexample to sufficiency of m_i ≥ n_i. Its exact maximum remains open, as do the classification of saturation and exact maxima for general represented types.
