# The Same Local Matrix on Every Chair

## Abstract

The adjoint criterion for a common local matrix on the central and outer chairs.

Let S be any coefficient type, z a distinguished element of S, and B a table on pairs of natural numbers with values in S. For natural endpoints g and p define the block b(g,p) to be zero if g is zero and the bitwise exclusive or of g and p otherwise. The local label l(g,p) is p if g is zero and g otherwise. The selector pick(t,x,y) gives x if t holds and y otherwise.

**Definition 1.1 (Coefficient from one slot to another).**

$$\forall (g,p,u,v : \mathbb{N}), \operatorname{entry}\left(z, B, g, p, u, v\right) = \operatorname{pick}\left(\operatorname{b}\left(g, p\right) = \operatorname{b}\left(u, v\right), \operatorname{B}\left(\operatorname{l}\left(g, p\right), \operatorname{l}\left(u, v\right)\right), z\right)$$

*Formalization.* `D5/S3/Quantum/AURICOmega/Klein64/ChairCoherence.entry` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Repeat B inside each block and use z between distinct blocks.

For each natural n let P be the ordered pairs of distinct endpoints from zero through n. Write I for the positive labels through n. Block numbers may exceed n and only their equality is used. For a slot x write r(x) for its reversal. Write K(x,y) for entry with parameters z and B and the endpoints of x followed by those of y. Take any function f from S to S. For complex coefficients take z to be zero and f to be complex conjugation. At n equal to seven each block then acts on seven of the fifty-six off-diagonal slots of the three-bit cube.

**Theorem 1.2 (A scalar fixed by conjugation).**

$$\operatorname{f}\left(z\right) = z \Rightarrow ((\forall (x,y : P), \operatorname{K}\left(x, y\right) = \operatorname{f}\left(\operatorname{K}\left(\operatorname{r}\left(x\right), \operatorname{r}\left(y\right)\right)\right)) \Leftrightarrow (\exists (c : S), \operatorname{f}\left(c\right) = c \land (\forall (i,j : I), \operatorname{B}\left(i, j\right) = \operatorname{pick}\left(i = j, c, z\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/Klein64/ChairCoherence.adjoint_iff_scalar` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reversing two distinct central slots places them in different outer blocks, so each off-diagonal coefficient equals z. Reversing both copies of a central slot in the coefficient with equal indices forces its diagonal coefficient to be fixed by f. The slot with two distinct positive endpoints compares their diagonal values. If I is empty take c equal to z. Conversely the block and local labels together recover the slot by exclusive or cancellation. Thus the scalar rule uses c for equal slots and z otherwise, and reversal preserves equality of slots.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/ChairCoherence.adjoint_iff_scalar`
- Truth anchor: `D5/S3/Quantum/AURICOmega/Klein64/ChairCoherence.entry`
