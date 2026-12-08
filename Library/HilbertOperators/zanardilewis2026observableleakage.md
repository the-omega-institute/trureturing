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
- The coupled Choi bound, common-divisor construction, five-dimensional obstruction and reciprocal-sector maximum have paper proofs and registered Lean targets. [Proofs and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1785)
- Repository context: [the long-time algebra OTOC minimum](../../Blueprint/D5/S3/Quantum/Information/AlgebraOTOCLongTimeMinimum.md) supplies the existing sector convention and projections. The orbit problem below varies U over U(D) and imposes no Hamiltonian or non-resonance condition.

## Orbit setup

Write A = ⊕_i I_(m_i) ⊗ M_(n_i), where m_i is the multiplicity, n_i is the logical factor dimension and D = Σ_i m_i n_i. All sector dimensions are positive integers, and all traces and partial traces are unnormalized. Set f_A(U) = K(A, UAU*) and L_A = max_{U ∈ U(D)} f_A(U). This optimization is over the full unitary orbit and requires no Hamiltonian.

## Orbit bound and coupled Choi traces

Zanardi and Lewis give the bound L_A ≤ 1 − max{dim A, dim A′}/D² in Proposition 2. Equality holds exactly when the smaller-dimensional member of (A, A′) has a quasi-orthogonal unitary conjugate. Quasi-orthogonality means that conditional expectation onto the original algebra restricts on its conjugate to X ↦ Tr(X)I_D/D. [Source](https://arxiv.org/abs/2612.07803v1)

For the block U_ij from sector j to sector i, define T_ij(B) = Tr_(m_i)[U_ij(I_(m_j) ⊗ B)U_ij*]. Its unnormalized Choi matrix J_ij has trace t_ij = ‖U_ij‖HS² and rank at most r_ij = min(m_i m_j, n_i n_j). The retained-weight identity is D[1 − f_A(U)] = Σ_ij ‖J_ij‖HS²/(m_i n_j). Since t_ij ≥ 0, Σ_j t_ij = m_i n_i and Σ_i t_ij = m_j n_j, the coupled trace bound is D(1 − L_A) ≥ min_t Σ_ij t_ij²/(m_i n_j r_ij), with these row and column constraints. In Choi coordinates, the block Gram criterion of Kim et al. requires J_ij = (m_i m_j/D)I_(n_i n_j) for every pair for a quasi-orthogonal conjugate of A. This forces m_i ≥ n_i for every sector. [Kim et al., Theorem 4.4](https://arxiv.org/abs/2504.18741v1)

## A common-divisor construction

If every m_i has a common divisor h ≥ max_i n_i, write m_i = h k_i and N = Σ_i k_i n_i. Identify the space with C^h ⊗ C^N, apply a clock controlled by the input logical index, the normalized Fourier matrix F_N on the second factor, then a shift controlled by the output logical index. In each sector pair, distinct Weyl labels make the realigned columns orthogonal with common squared norm k_i k_j h/N = m_i m_j/D. Thus all required Choi matrices are realized simultaneously and the dimension bound is attained. This includes a single sector with m ≥ n and a common multiplicity at least max_i n_i. The construction uses the controlled Weyl and Fourier method. [Petz, Theorem 4 and Example 5](https://arxiv.org/abs/quant-ph/0610189)

## A five-dimensional obstruction and an attainable witness

For A = (I_2 ⊗ M_2) ⊕ C on C^5, every sector satisfies m_i ≥ n_i and the orbit maximum is strictly below 4/5. At putative saturation, the scalar block has modulus 1/√5 and the normalized boundary vectors are maximally entangled. Local basis changes align them with one Bell vector. Unitarity makes the 4-by-4 block scalar on that vector and unitary on its complement. Local rotations and a two-sided real orthogonal decomposition reduce it to Pauli-vector eigenvalues λ_0, λ_1, λ_2, λ_3 with |λ_0| = 1/√5 and |λ_1| = |λ_2| = |λ_3| = 1. Flatness of their four-character Fourier transform forces |Re(λ_i conjugate(λ_j))| ≤ 1/√5 for distinct i,j ∈ {1,2,3}. Their real Gram matrix has rank at most two and squared Frobenius norm at least 9/2, while these bounds give at most 21/5. This contradiction and compactness give the strict orbit gap.

An exact attainable leakage value is 1 − (21 − 8r − 6r² + 25r⁴)/80 ≈ 0.78693409, where r is the unique positive root of 25r³ − 3r − 2 = 0. Use eigenvalues 1, i, −i on the three remaining Pauli vectors, and the real orthogonal block [[r, √(1 − r²)], [√(1 − r²), −r]] on the Bell vector and scalar sector. Substitution in the retained-weight identity gives this lower bound for L_A. A two-qubit operator Schmidt inequality gives the upper bound 4/5 − 4κ/[5(25 + 4κ)] ≈ 0.79465636 with κ = 3 − 2√2. The exact maximum for this type remains open. [Quantitative upper bound](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7503521647)

## The reciprocal-sector orbit maximum

For k copies each of the sector types (p,q) and (q,p), with integers k ≥ 1 and 1 ≤ p ≤ q, D = 2kpq and the exact maximum is L_A = 1 − (p² + q²)/[kp²(p² + 3q²)]. In particular, (2,3),(3,2) on C^12 gives 111/124. The dimension bound is attained exactly when p = q.

The coupled trace problem reduces to minimizing 2(q/p)x² + (q/p + p/q)(1 − x)² on [0,1], with minimizer x = (p² + q²)/(p² + 3q²). Let S swap C^q ⊗ C^p with C^p ⊗ C^q, and choose W on C^q ⊗ C^p by the controlled-clock, Fourier and controlled-shift construction, with realigned Gram matrix (q/p)I. The two-sector unitary has diagonal blocks √x SWS* and √x W*, and off-diagonal blocks √(1 − x)S and −√(1 − x)S*. Its four Choi matrices have flat nonzero spectra at maximal rank and attain the trace bound. A Fourier matrix on the k-copy index spreads the traces uniformly while preserving equality. The general classification of orbit saturation and the general orbit maximum remain open.
