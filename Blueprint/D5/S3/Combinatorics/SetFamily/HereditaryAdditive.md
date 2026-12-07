# Additive Closure for Hereditary Equal Partitions

## Abstract

Hall matching closes feasible hereditary partition counts under nonnegative sums.

**Definition 1.1 (Uniform partitions).**

Lean statement: `D5/S3/Combinatorics/SetFamily/HereditaryAdditive.UniformPartition`

*Formalization.* `D5/S3/Combinatorics/SetFamily/HereditaryAdditive.UniformPartition` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An equivalence from a finite ground set to a rectangle with k rows and n/k columns presents a partition into k equal parts. Each row must lie in the specified family of subsets.

**Theorem 1.2 (Additive closure at divisor counts).**

Lean statement: `D5/S3/Combinatorics/SetFamily/HereditaryAdditive.uniformPartition_of_sum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SetFamily/HereditaryAdditive.uniformPartition_of_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a finite nonempty ground set have n elements and let its admissible sets be closed under taking subsets. Suppose that each count a(i) in a finite indexed family admits a uniform partition. Choose arbitrary natural coefficients u(i). If their weighted sum k divides n, there is a uniform partition into k admissible parts of size n/k.

Give each block of source partition i exactly u(i) copies with n/k slots per copy. An element may use a slot when it belongs to its source block. For any subset of elements, the number of blocks it meets in each partition, times that partition's block size, bounds its cardinality. Weighting these inequalities gives Hall's bound. The matching is bijective because there are n slots. Each new block lies in its source block and is therefore admissible.

## References

- Truth anchor: `D5/S3/Combinatorics/SetFamily/HereditaryAdditive.UniformPartition`
- Truth anchor: `D5/S3/Combinatorics/SetFamily/HereditaryAdditive.uniformPartition_of_sum`
