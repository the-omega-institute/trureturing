# Unitarily invariant norms and symmetric diagonal gauges

## Abstract

Unitarily invariant norms and symmetric diagonal gauges.

**Definition 1.1 (Unitarily invariant complex matrix norms).**

Lean statement: `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.UINorm`

*Formalization.* `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.UINorm` (`✓ std3`).

*Citation.* Rajendra Bhatia (1997). *Matrix Analysis*. DOI: [10.1007/978-1-4612-0653-8](https://doi.org/10.1007/978-1-4612-0653-8). URL: <https://doi.org/10.1007/978-1-4612-0653-8>.

*Commentary.*

For each natural n, UINorm consists of a real-valued function N on complex n by n matrices that is nonnegative, vanishes exactly at zero, is subadditive, satisfies N(cX)=|c|N(X) for every complex scalar c, and satisfies N(UXV)=N(X) for unitary U and V.

**Theorem 1.2 (Symmetric gauge representation).**

Lean statement: `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_eq_singularValues`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_eq_singularValues` (`✓ std3`). ∎

*Citation.* Rajendra Bhatia (1997). *Matrix Analysis*. DOI: [10.1007/978-1-4612-0653-8](https://doi.org/10.1007/978-1-4612-0653-8). URL: <https://doi.org/10.1007/978-1-4612-0653-8>.

*Commentary.*

For every complex square matrix X, N(X)=N(diag(s(X))), where s(X) is its nonnegative singular-value vector. Thus the real diagonal gauge γ(x)=N(diag(x)) represents N as γ(s(X)); no ordering of the singular values is required.

**Theorem 1.3 (Adjoint invariance).**

Lean statement: `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_conjTranspose`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_conjTranspose` (`✓ std3`). ∎

*Citation.* Rajendra Bhatia (1997). *Matrix Analysis*. DOI: [10.1007/978-1-4612-0653-8](https://doi.org/10.1007/978-1-4612-0653-8). URL: <https://doi.org/10.1007/978-1-4612-0653-8>.

*Commentary.*

For every complex square matrix X, N(X*)=N(X). Singular-value decomposition exchanges the two unitary factors and preserves the nonnegative diagonal.

**Theorem 1.4 (Transpose invariance).**

Lean statement: `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_transpose`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_transpose` (`✓ std3`). ∎

*Citation.* Rajendra Bhatia (1997). *Matrix Analysis*. DOI: [10.1007/978-1-4612-0653-8](https://doi.org/10.1007/978-1-4612-0653-8). URL: <https://doi.org/10.1007/978-1-4612-0653-8>.

*Commentary.*

For every complex square matrix X, N(Xᵀ)=N(X), including matrices with nonreal entries. Transposing a singular-value decomposition preserves its diagonal and gives unitary factors.

**Theorem 1.5 (Coordinate contractions).**

Lean statement: `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_diagonal_contract`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_diagonal_contract` (`✓ std3`). ∎

*Citation.* Rajendra Bhatia (1997). *Matrix Analysis*. DOI: [10.1007/978-1-4612-0653-8](https://doi.org/10.1007/978-1-4612-0653-8). URL: <https://doi.org/10.1007/978-1-4612-0653-8>.

*Commentary.*

For real vectors x and c with |cᵢ|≤1 at every coordinate, N(diag(cᵢxᵢ))≤N(diag(x)). A convex combination with a diagonal sign reflection contracts one coordinate, and iteration contracts them all.

**Theorem 1.6 (Absolute coordinate domination).**

Lean statement: `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_diagonal_mono`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_diagonal_mono` (`✓ std3`). ∎

*Citation.* Rajendra Bhatia (1997). *Matrix Analysis*. DOI: [10.1007/978-1-4612-0653-8](https://doi.org/10.1007/978-1-4612-0653-8). URL: <https://doi.org/10.1007/978-1-4612-0653-8>.

*Commentary.*

For real vectors x and y satisfying |xᵢ|≤|yᵢ| at every coordinate, N(diag(x))≤N(diag(y)). Zero coordinates are permitted.

**Theorem 1.7 (Permutation invariance of the gauge).**

Lean statement: `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_diagonal_perm`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_diagonal_perm` (`✓ std3`). ∎

*Citation.* Rajendra Bhatia (1997). *Matrix Analysis*. DOI: [10.1007/978-1-4612-0653-8](https://doi.org/10.1007/978-1-4612-0653-8). URL: <https://doi.org/10.1007/978-1-4612-0653-8>.

*Commentary.*

For every real vector x and every permutation σ, N(diag(x∘σ))=N(diag(x)). Permutation conjugation preserves the norm.

**Theorem 1.8 (The gauge of a permutation matching).**

Lean statement: `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_diagonal_permMatrix`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_diagonal_permMatrix` (`✓ std3`). ∎

*Citation.* Rajendra Bhatia (1997). *Matrix Analysis*. DOI: [10.1007/978-1-4612-0653-8](https://doi.org/10.1007/978-1-4612-0653-8). URL: <https://doi.org/10.1007/978-1-4612-0653-8>.

*Commentary.*

For real diagonal weights a and b and a permutation matrix Pσ whose row i has its nonzero entry at column σ(i), N(diag(a)Pσdiag(b))=N(diag(aᵢbσ(i))). No sign assumption on the weights is needed.

**Theorem 1.9 (Fan dominance for diagonal gauges).**

Lean statement: `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_diagonal_weakMajorization`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_diagonal_weakMajorization` (`✓ std3`). ∎

*Citation.* Rajendra Bhatia (1997). *Matrix Analysis*. DOI: [10.1007/978-1-4612-0653-8](https://doi.org/10.1007/978-1-4612-0653-8). URL: <https://doi.org/10.1007/978-1-4612-0653-8>.

*Commentary.*

Let z and q be nonnegative real vectors, with z decreasing. If every initial sum of z is at most the corresponding initial sum of q, then N(diag(z))≤N(diag(q)). In particular, weak majorization of decreasing nonnegative vectors implies the norm inequality; the stated hypothesis does not require q to be decreasing.

## Singular local Rényi additivity in crossing subspaces

The cited paper's Theorems 11 and 15 prove invertible local additivity and tensorization of quadratic growth at arbitrary rank. Section VI asks whether singular local minima without quadratic growth tensorize for 1/2<α<1. See `D5/L/HilbertOperators/yanggour2026localrenyi` and [arXiv:2612.06433v1](https://arxiv.org/abs/2612.06433v1). The crossing-subspace theorem has a [paper proof](https://github.com/the-omega-institute/trureturing-requests/issues/1782).

Fix 1<p=2α<2, normalized rectangular X_i=diag(D_i,0) with positive diagonal D_i, and complex spaces K_i=ℂX_i⊕W_i whose tangent matrices have blocks H=[0 B_i(H); C_i(H) 0]. Put q_i=Tr(D_i^p) and Q_i(H)=(p/2)Σ_j(d_ij^(p−2)−q_i)(‖B_i(H)_(j,:)‖HS²+‖C_i(H)_(:,j)‖HS²). If Q_i≥0 and C_i(H)D_i⁻¹B_i(H)≠0 for every nonzero H∈ker Q_i, then X=⊗_i X_i is a strict local minimum modulo phase of f_p(Y)=Σ_j σ_j(Y)^p on the Hilbert–Schmidt unit sphere of ⊗_i K_i.

In the chart Y=(X+Z)/√(1+‖Z‖HS²), Z∈(⊗_i K_i)∩X⊥, split Z=x+w into singleton directions H_i and mixed sectors w_S, |S|≥2, and let Δ(w) be the product null–null compression. Define q(x)=Σ_i(∏_{j≠i}q_j)Q_i(H_i), ⟨H,R_i H⟩=q_i‖H‖HS²+(2/p)Q_i(H), and P(w)=(p/2)Σ_|S|≥2(∏_{j∉S}q_j)⟨w_S,[(⊗_{i∈S}R_i)−(∏_{i∈S}q_i)I]w_S⟩. With fixed X_j in the other factors, both q and P are nonnegative. For sufficiently small Z the increment f_p(Y)−f_p(X) is bounded above and below by positive constants times q(x)+P(w)+‖x‖HS^(4α)+‖Δ(w)‖HS^(2α). Constants depend on the fixed data. A nonzero factor direction in ker Q_i has exact |t|^(4α) growth and fails quadratic growth.

For a nonflat example take D=diag(d_1,…,d_r)>0 with r≥2 and Σ_j d_j²=1, e=(d_1,…,d_r)ᵀ, and B(h)=e hᵀ, C(h)=h eᵀ for h∈ℂ^m, with arbitrary m≥1. Ordinary transpose makes this family complex-linear. Then Q=0 and C(h)D⁻¹B(h)=(Σ_j d_j)hhᵀ≠0 for h≠0. One explicit spectrum is D=diag(√3/2,1/2). For finite products of these examples, q=P=0 and Δ is injective on w, giving growth ‖x‖^(4α)+‖w‖^(2α). Flat spectra also qualify.

The proof separates the analytic positive singular cluster from the small cluster governed by S_Z=Δ(w)−Z_null,support(⊗_iD_i)⁻¹Z_support,null. One has ker P|_S=⊗_{i∈S}ker Q_i; the Schur hypothesis makes B_i and C_i injective on these kernels, so Δ controls ker P. Singleton-null diagonal blocks of S_Z give coercivity of ‖x‖² after adding q(x). Singular-value min–max and sign symmetries then absorb the regular Taylor errors into the displayed scales. The source note contains the quantitative proof outline.

For channel outputs YY*, H_α(YY*)=log(f_p(Y))/(1−α), so the same local result and growth scales transfer through the coefficient-matrix dictionary. The general question for singular local minima remains open.

## One-factor quadratic growth and local Rényi additivity

For two local minima and 2/3≤α<1, the product remains a local minimum if its regular quadratic form is positive on all nonzero mixed directions with zero null–null compression. The product is strict modulo phase when both factors are strict. Yang–Gour's coefficient comparison supplies the mixed curvature when either factor has quadratic growth. The other factor can be an arbitrary singular local minimum with flatter growth.

The proof uses strong convexity in the small singular cluster and Hölder descent for the factor gradients in moving Schmidt coordinates. At α=2/3 the projected gradients on the null-compression kernels have a vanishing Hölder coefficient, while the small cluster supplies arbitrarily large transverse curvature near the product. This gives uniform control of the mixed derivative. [Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1782#issuecomment-7496912824)

## References

- Truth anchor: `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_conjTranspose`
- Truth anchor: `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_diagonal_contract`
- Truth anchor: `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_diagonal_mono`
- Truth anchor: `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_diagonal_perm`
- Truth anchor: `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_diagonal_permMatrix`
- Truth anchor: `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_diagonal_weakMajorization`
- Truth anchor: `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_eq_singularValues`
- Truth anchor: `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.N_transpose`
- Truth anchor: `D5/S3/Quantum/Schatten/UnitarilyInvariantNorm.UINorm`
- Dependency: [D5/S3/Geometry/AlphaGeometry/MajorizationTransfer](../../Geometry/AlphaGeometry/MajorizationTransfer.md)
- Dependency: [D5/S3/Quantum/Foundation/FiniteTraceDistance](../Foundation/FiniteTraceDistance.md)
- Dependency: [D5/S3/Quantum/Schatten/CompoundMatrices](CompoundMatrices.md)
