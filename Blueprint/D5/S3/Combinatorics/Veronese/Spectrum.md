# Simple positive spectrum of the Veronese determining matrix

## Abstract

The Veronese determining matrix has a simple positive real spectrum.

For b ≥ 2 and natural m,r with d=m−r−1 ≥ 1, let U be the determiningMatrix whose one-based entry in row i and column j is the coefficient of z^(r(b−1)+bi−j) in (1+z+⋯+z^(b−1))^m. The theorem below gives the same d roots over the reals and after complexification.

**Theorem 1.1 (Positive simple roots and real and complex factorizations).**

$$\lambda_{1}>...>\lambda_{d}>0\quad\left(\operatorname{charpoly}_{\mathbb{R}}\right)\left(U\right)=\prod_{i=1}^{d} (X-\lambda_{i})\quad\left(\operatorname{charpoly}_{\mathbb{C}}\right)\left(\iota\left(U\right)\right)=\prod_{i=1}^{d} (X-\iota\left(\lambda_{i}\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Veronese/Spectrum.determiningMatrix_charpoly_eq_prod_X_sub_C` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Josep Àlvarez Montaner (2019). *Generating functions associated to Frobenius algebras*. DOI: [10.1016/j.laa.2019.08.008](https://doi.org/10.1016/j.laa.2019.08.008). URL: <https://arxiv.org/abs/1802.07096v2>.

*Commentary.*

There is a strictly decreasing family of d positive real numbers λ₁>⋯>λ_d>0. The real characteristic polynomial is the product of the linear factors X−λᵢ, and the characteristic polynomial of the matrix obtained by applying Complex.ofRealHom entrywise is the product of X−λᵢ viewed in ℂ. The strict order makes every root distinct, so each occurs with algebraic multiplicity one. When d=1 the statement is the one positive scalar factor supplied by the positive diagonal entry.

The proof starts with the full coefficient matrix. Finite knot deletion of divided-difference windows gives total nonnegativity, while the coefficient-decimation operator is polynomial dilation with positive diagonal factors b,b²,…,b^(m−1). Complementary-minor identities then give positive principal minors for every trailing block. Positive adjacent entries and Schur-complement reduction give the required adjacent bordered minors. Every compound is primitive because collision-free adjacent moves connect its subset indices and the diagonal is positive.

Over ℂ, triangularization and the exterior-power coordinate calculation identify the roots of each compound with products of distinct positions in the list of roots of U, retaining multiplicities. Perron–Frobenius gives one positive, algebraically simple strictly dominant product at each order from 1 to d. A tie between consecutive moduli would give two dominant compound roots, so the moduli are strictly ordered. The positive prefix products at successive orders yield the positive real roots by successive ratios.

For the source question, take b=p with p prime, retain the source's positive integers r,m with r+1<m, and set d=m−r−1. With one-based indices the Lean indices have values a=i−1 and c=j−1. The coefficient argument b(r+a+1)−(r+c+1) is exactly r(p−1)+pi−j. Thus the theorem applies to the original matrix U. At m=r+2 its sole entry equals the coefficient of z^(p−1) by digit complementation, so it is binomial(p+m−2,m−1). The coefficient-matrix theorem also permits composite bases and r=0.

Àlvarez Montaner posed the distinct-eigenvalue question in §5 after the determining matrix and its complexity recurrence in §4.3 and Theorem 4.4. Enescu–Yao use the same determining matrix and treat the scalar endpoint and the dominant Perron root. Holte's carries matrix, the Diaconis–Fulman carries analysis, and Brenti–Welker's coefficient-decimation diagonalization supply full-matrix context. Jia's discrete-spline total-positivity theorem and the oscillation criterion of Gantmacher–Krein and Pinkus supply general matrix precedents. The contribution here is the checked application to the original trailing principal block for all admissible parameters. Priority for this application remains undetermined.

## References

- Truth anchor: `D5/S3/Combinatorics/Veronese/Spectrum.determiningMatrix_charpoly_eq_prod_X_sub_C`
- Dependency: [D5/S3/Combinatorics/Graph/PerronFrobenius/MCMCSupplier/LinearAlgebra/Matrix/PerronFrobenius/Dominance](../Graph/PerronFrobenius/MCMCSupplier/LinearAlgebra/Matrix/PerronFrobenius/Dominance.md)
- Dependency: [D5/S3/Combinatorics/Veronese/CompoundExteriorPower](CompoundExteriorPower.md)
- Dependency: [D5/S3/Combinatorics/Veronese/PositiveBlock](PositiveBlock.md)
