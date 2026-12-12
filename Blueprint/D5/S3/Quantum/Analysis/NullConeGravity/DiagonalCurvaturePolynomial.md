# Diagonal curvature energy and trace

## Abstract

The diagonal power-law energy polynomial and scalar-curvature coefficient have a unique common zero for positive powers.

**Theorem 1.1 (Exact coefficients and common zero).**

Lean statement: `D5/S3/Quantum/Analysis/NullConeGravity/DiagonalCurvaturePolynomial.diagonal_curvature_polynomial`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/NullConeGravity/DiagonalCurvaturePolynomial.diagonal_curvature_polynomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For real moments p and Q, put A=p−Q, B=p−1 and C=Q+p²−2p. Combining the supplied coefficients of the R² and Ricci² energy variations with weights two and four gives F=p²(p²−12p+18)+(6−4p)Q−9Q². On C=0 the exact factorization is F(p,2p−p²)=4p(p−1)²(3−2p).

Under p>0 and Q<p², the common zero F=C=0 occurs exactly at p=3/2 and Q=3/4. The factor p is nonzero, and p=1 would force Q=1. When p and Q are the sum and squared sum of three strictly positive powers, the common zero is equivalent to each power equaling one half.

For 0<p<2 the diagonal power-law experiment supplies admissible moment intervals contained in Q<p² and derives the stated curvature coefficient formulas. Its stress estimates and geometric conclusions are supplied by the written proof. [Diagonal power-law endpoint obstruction](https://github.com/the-omega-institute/trureturing-experiments/issues/3016)

## References

- Truth anchor: `D5/S3/Quantum/Analysis/NullConeGravity/DiagonalCurvaturePolynomial.diagonal_curvature_polynomial`
