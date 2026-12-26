# Obstructions to total K-application

## Abstract

Associativity and finiteness give separate obstructions to the K-law for total application.

**Theorem 1.1 (Associative application).**

Lean statement: `D5/S3/Algebra/KObstruction.associative_k_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/KObstruction.associative_k_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an associative total operation on a carrier, there exists an element k satisfying (k applied to x) applied to y = x for every x and y exactly when the carrier is nonempty and has at most one element. Associativity and the K-law force each product to be its left input, then every element equals k.

**Theorem 1.2 (Finite application).**

Lean statement: `D5/S3/Algebra/KObstruction.finite_k_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/KObstruction.finite_k_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite carrier with an arbitrary total application, the same K-law exists exactly in the one-element case. Left application by k is injective since applying the result to k recovers the input. It is surjective by finiteness. An input sent to k then forces left application by k to be constant.

## References

- Truth anchor: `D5/S3/Algebra/KObstruction.associative_k_iff`
- Truth anchor: `D5/S3/Algebra/KObstruction.finite_k_iff`
