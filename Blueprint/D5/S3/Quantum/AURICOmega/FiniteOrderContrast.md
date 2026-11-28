# Rational contrast for finite-order endomorphisms

## Abstract

When does a relation between finite-order complex endomorphisms force a rational coefficient?

**Theorem 1.1 (The coefficient is one half).**

Lean statement: `D5/S3/Quantum/AURICOmega/FiniteOrderContrast.rational_eq_half_of_endomorphisms_of_ne_one`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/FiniteOrderContrast.rational_eq_half_of_endomorphisms_of_ne_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let U and V have finite order on a complex vector space and let U differ from the identity. If (V − dI)U = V − dV² for rational d with 0 < d < 3/2 and d ≠ 1, then d = 1/2.

Each vector belongs to a finite V-orbit span, on which V is diagonalizable. The number d cannot be a V-eigenvalue because every such eigenvalue has modulus one. The relation makes U scalar on each V-eigenspace. Choose one where its scalar u differs from one, and write v for the associated V-eigenvalue. Both u and v are roots of unity.

For d = p/q in lowest terms the scalar relation gives q(1 − u) = p(v − u/v). Bézout's identity makes (v − u/v)/q an algebraic integer. It is nonzero, and all conjugates have modulus at most 2/q. Its field norm forces q ≤ 2. The given range and the exclusion of one leave d = 1/2.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/FiniteOrderContrast.rational_eq_half_of_endomorphisms_of_ne_one`
