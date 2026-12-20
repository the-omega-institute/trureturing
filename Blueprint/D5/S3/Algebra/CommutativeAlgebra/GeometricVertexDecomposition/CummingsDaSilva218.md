# Cummings and Da Silva, Question 2.18

## Abstract

The two coefficient ideals agree in the equal-radical case of the modified substitution recursion.

**Theorem 1.1 (Equality of the coefficient ideals).**

Lean statement: `D5/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/CummingsDaSilva218.result`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/CummingsDaSilva218.result` (`✓ std3`). ∎

*Resolves.* `Problems/cummings-da-silva-2026-question-2-18` (proved) by `D5/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/CummingsDaSilva218.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cummings-da-silva-2026-question-2-18","declaration_gid":"D5/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/CummingsDaSilva218.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Mike Cummings and Sergio Da Silva (2026). *Applications of geometric vertex decomposition allowing substitution*. URL: <https://arxiv.org/abs/2612.22507v1>.

*Commentary.*

Work over an arbitrary field in a finite set of variables, and choose a distinguished variable y. Let I be unmixed and use a y-compatible Gröbner basis to form C and N in the original ring. Suppose the y-degree initial ideal is C ∩ (N + (yᵈ)) for d > 0 and C and N have equal radicals.

Delete condition (ii) of Definition 2.13, retaining unmixedness at recursive nodes. Require either that both original-ring ideals satisfy this recursion or that both contractions to the remaining-variable ring satisfy it. In either case C = N in the original ring.

The recursion handles zero, unit, and variable-power ideals. At a decomposition, the initial quotient localized at a minimal prime agrees with a polynomial or truncated polynomial branch. Self-injectivity passes through these branches, and the dimension of each minimal component gives incidence with the special Rees fiber. Inverting the regular parameter and descending across the Laurent extension transfers self-injectivity to the original quotient at its minimal primes.

In the ambient reading, polynomial descent supplies self-injectivity and unmixedness for the coefficient quotient. The contraction reading supplies them directly. The Artinian local socle criterion then gives the simple socles used in the degree-initial coefficient equality theorem.

## References

- Truth anchor: `D5/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/CummingsDaSilva218.result`
- Dependency: [D5/S3/Algebra/CommutativeAlgebra/ArtinianLocalInjectiveDescent](../ArtinianLocalInjectiveDescent.md)
- Dependency: [D5/S3/Algebra/CommutativeAlgebra/GeometricVertexDecomposition/Recursion](Recursion.md)
