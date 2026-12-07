# Positive Fejér First Quadrature

## Abstract

Fejér's first rule integrates low-degree real polynomials against Lebesgue measure on the unit dyadic block.

**Theorem 1.1 (Positive exactness on the midpoint cosine nodes).**

Lean statement: `D5/S3/Analytic/FejerFirstQuadrature.fejer_first_exact`

*Proof.* Machine-checked in Lean as `D5/S3/Analytic/FejerFirstQuadrature.fejer_first_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every positive natural node count m, index the nodes by i in Fin m. The angle is αᵢ = π(i + 1/2)/m and the node is 3/2 + cos(αᵢ)/2. With q = floor((m−1)/2), the weight is (1 − Σ from r = 1 to q of 2 cos(2rαᵢ)/(4r²−1))/m. Every weight is strictly positive, their sum is one, and their weighted evaluation sum equals the interval integral from 1 to 2 for every real polynomial of degree less than m, including the zero polynomial.

Apply Mathlib's Chebyshev–Gauss identity to products of modes below m to obtain discrete orthogonality at the midpoint cosine nodes. Substitution by cosine gives the Lebesgue moments, which after dividing by two are zero at odd modes and 1/(1−k²) at even modes. The chosen weights reproduce these moments. Their positivity follows from the telescoping bound Σ from r = 1 to q of 2/(4r²−1) = 1 − 1/(2q+1). The Chebyshev basis and the affine substitution x = 3/2 + u/2 give exactness on [1,2]. The constant polynomial gives normalization.

This is the affine form of the rule in Jörg Waldvogel, Fast Construction of the Fejér and Clenshaw–Curtis Quadrature Rules, Section 2 and equation (2.3). For an even node count the last cosine term in that formula vanishes at every midpoint node. The affine factor halves the original weights and gives the nodes required by request #961. https://people.math.ethz.ch/~joergw/Papers/fejer.pdf

## References

- Truth anchor: `D5/S3/Analytic/FejerFirstQuadrature.fejer_first_exact`
