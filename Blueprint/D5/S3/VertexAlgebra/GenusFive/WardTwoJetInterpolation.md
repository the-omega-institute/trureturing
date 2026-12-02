# Ward two-jet interpolation

## Abstract

Ward two-jet interpolation

**Theorem 1.1 (Exact degree test for three boundary jets).**

Lean statement: `D5/S3/VertexAlgebra/GenusFive/WardTwoJetInterpolation.exists_degree_le_with_twoJet_iff`

*Proof.* Machine-checked in Lean as `D5/S3/VertexAlgebra/GenusFive/WardTwoJetInterpolation.exists_degree_le_with_twoJet_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Over a commutative coefficient ring, take a monic polynomial D coprime to its derivative. Prescribe arbitrary residues A₀, A₁ and A₂ modulo D for the polynomial, its derivative and its second Hasse derivative. Suppose R has those residues and degree below the degree of D³. For every natural degree bound b, a polynomial of degree at most b with the prescribed residues exists exactly when R has degree at most b.

Apply the derivative product rule to a difference divisible by D to extract a second factor of D. The second Hasse product rule then leaves (D′)² times the remaining quotient modulo D. Coprimality extracts the third factor. Thus any two solutions are congruent modulo D³. Monic remainder does not increase degree, and R itself realizes the converse.

In the genus-five pencil calculation the simple-node discriminant is D. The Taylor coefficients through order two give the three residues by Chinese remaindering, and R is the Hermite interpolant reduced modulo D³. The degree-96 cutoff applies to this canonical representative once the transported boundary jets have been supplied.

## References

- Truth anchor: `D5/S3/VertexAlgebra/GenusFive/WardTwoJetInterpolation.exists_degree_le_with_twoJet_iff`
