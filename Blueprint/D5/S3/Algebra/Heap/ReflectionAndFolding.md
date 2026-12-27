# Reflections and folds in a heap

## Abstract

Repeated reflection in a heap gives the powers of a group element, and folding a chain of comparisons leaves only its two ends.

A ternary operation T satisfies the heap laws when T(x, x, z) = z, T(x, z, z) = x and T(T(x, y, z), u, v) = T(x, y, T(z, u, v)). The group anchored at a has the product T(x, a, z) and the unit a, and power(a, b, n) is the n-th power of b in it.

For a sequence of points x and a start c, fold(x, c, 0) = c and fold(x, c, n + 1) = T(x at n + 1, x at n, fold(x, c, n)). In a group, increments(x, n) is the product of the factors x at k + 1 times the inverse of x at k, for k from n − 1 down to 0, with later factors on the left.

Equality in the statements is a relation that comes with the operation and that the laws make a congruence. Ordinary equality is one such relation, and equality of the represented rational point is another.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Reflection sequences are power sequences).**

$$\operatorname{HeapLaws}\left(T\right) \Rightarrow {(\forall a, b, x, \left(\left(x_{0} = a \land x_{1} = b\right) \land {(\forall n, x_{{n + 2}} = \operatorname{T}\left(x_{{n + 1}}, x_{n}, x_{{n + 1}}\right))}\right) \Leftrightarrow {(\forall n, x_{n} = \operatorname{power}\left(a, b, n\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/Heap/ReflectionAndFolding.reflection_iff_powers` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each point is the reflection of the point before the last one in the last one. The two starting points determine the whole sequence.

This is Omega.Heap.Laws.reflection_iff_pow.

**Theorem 1.2 (A fold depends on the two ends of the chain).**

$$\operatorname{HeapLaws}\left(T\right) \Rightarrow {(\forall x, c, n, \operatorname{fold}\left(x, c, n\right) = \operatorname{T}\left(x_{n}, x_{0}, c\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/Heap/ReflectionAndFolding.chain_fold_eq_ends` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

All intermediate points cancel, whatever the length of the chain.

This is Omega.Heap.Laws.chainFold_eq.

**Theorem 1.3 (A fold that starts at the first point ends at the last).**

$$\operatorname{HeapLaws}\left(T\right) \Rightarrow {(\forall x, n, \operatorname{fold}\left(x, x_{0}, n\right) = x_{n})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/Heap/ReflectionAndFolding.chain_fold_eq_last` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is Omega.Heap.Laws.chainFold_eq_last.

**Theorem 1.4 (The ordered product of increments telescopes).**

$$\operatorname{GroupLaws}\left(G\right) \Rightarrow {(\forall x, n, \operatorname{increments}\left(x, n\right) = \operatorname{mul}\left(x_{n}, \operatorname{inv}\left(x_{0}\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Algebra/Heap/ReflectionAndFolding.chain_steps_telescope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The group need not be commutative.

This is Omega.GroupOps.Laws.increments_telescope.

## References

- Truth anchor: `D5/S3/Algebra/Heap/ReflectionAndFolding.chain_fold_eq_ends`
- Truth anchor: `D5/S3/Algebra/Heap/ReflectionAndFolding.chain_fold_eq_last`
- Truth anchor: `D5/S3/Algebra/Heap/ReflectionAndFolding.chain_steps_telescope`
- Truth anchor: `D5/S3/Algebra/Heap/ReflectionAndFolding.reflection_iff_powers`
