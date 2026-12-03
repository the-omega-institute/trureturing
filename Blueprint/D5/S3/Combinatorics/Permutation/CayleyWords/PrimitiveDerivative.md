# A bijection for the derivative of primitive Cayley words

## Abstract

The derivative of primitive Cayley words is naturally equivalent to the ordered Cayley product.

Cerbai, Claesson, Ernst and Golab give the species identity in Theorem 7.2 of Pattern-avoiding Cayley permutations via combinatorial species, Australasian Journal of Combinatorics 94(2), 267–299. They request a bijective proof on page 292. Conjecture 7.4 on page 293 concerns a separate weighted scalar identity.

Prodinger published Urbanek’s bijection for unordered nonconsecutive partitions. Retaining the rank of the removed endpoint block gives an ordered lift by the one-bar preferential arrangement construction. The equivalence here uses the positive-slot scan. Priority for that scan is unassigned.

**Definition 1.1 (Surjective words).**

Lean statement: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.SurjWord`

*Formalization.* `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.SurjWord` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A word on a position type is a surjection to a designated alphabet.

**Definition 1.2 (Position subsets).**

Lean statement: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.Part`

*Formalization.* `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.Part` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A Boolean partition of the positions specifies an ordered pair of complementary subtypes.

**Definition 1.3 (Words on complementary positions).**

Lean statement: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.Factors`

*Formalization.* `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.Factors` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each part carries a surjective word with its own designated alphabet.

**Definition 1.4 (Cayley product).**

Lean statement: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.WordProduct`

*Formalization.* `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.WordProduct` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each alphabet is an initial interval of independently chosen size. A Lean letter in Fin k with coordinate i denotes the positive letter i plus one.

**Definition 1.5 (Primitive words).**

Lean statement: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.PrimitiveWord`

*Formalization.* `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.PrimitiveWord` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A surjective word is primitive when the letters at the two ends of each order cover differ.

**Definition 1.6 (Primitive derivative).**

Lean statement: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.Prim`

*Formalization.* `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.Prim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Adjoin a new least position to the original ordered set and allow all alphabet sizes. The new position forces the source alphabet to be nonempty.

**Definition 1.7 (The two Cayley factors).**

Lean statement: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.CayProduct`

*Formalization.* `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.CayProduct` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The original positions are partitioned between the two ordered factors. Each part has the induced order and can have an empty alphabet.

**Definition 1.8 (Transport of primitive words).**

Lean statement: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.transportPrim`

*Formalization.* `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.transportPrim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Extend a position order isomorphism by fixing the new minimum, then precompose with its inverse. Letter values remain fixed.

**Definition 1.9 (Transport of the two factors).**

Lean statement: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.transportProduct`

*Formalization.* `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.transportProduct` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Relabel the partition and transport each word along the corresponding restriction of the order isomorphism. The two alphabet sizes remain fixed.

Every finite linear order has a unique increasing enumeration by Fin n. This enumeration supplies the successive positions for the scan and every order isomorphism preserves them. On three positions the primitive word 121 becomes 112 if the final two positions are exchanged. On the integers in their usual order there is no first position from which this finite scan could start. The family theorem ranges over finite linear orders within each universe. The concrete transport law also compares orders in different universes.

**Definition 1.10 (Slot scan and alphabet cut).**

Lean statement: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.primEquivCayProduct`

*Formalization.* `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.primEquivCayProduct` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Put the first letter a in slot zero and place the other letters in the positive slots in increasing order. At each subsequent position record the slot of its letter and exchange that slot with slot zero. The current letter in slot zero and primitivity force every recorded index to be positive. A prefix visits exactly the initial letters of its used slots together with the initial letter of slot zero, so surjectivity corresponds to using every positive slot. Cut the trace alphabet after a minus one and translate the upper interval down by that amount. To invert the cut, take the first alphabet size as a minus one, translate the second factor back, and interleave on the original labels. Replay the swaps from the recovered initial arrangement to reconstruct the input. On the empty ground set the source is the one-letter word and both factors are empty.

**Theorem 1.11 (Naturality under increasing relabeling).**

Lean statement: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.primEquivCayProduct_natural`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.primEquivCayProduct_natural` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any order isomorphism between finite linearly ordered sets, transporting the input before encoding gives the same pair as encoding before transporting both factors. Increasing relabeling preserves the numeric scan sequence and the cut depends only on the letter values. The inverse commutes with transport by the two inverse laws.

**Theorem 1.12 (A natural family of bijections).**

Lean statement: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.exists_natural_primitive_bijection`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.exists_natural_primitive_bijection` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A single family assigns a bijection to every finite linearly ordered ground set. For every increasing bijection of ground sets and every primitive word, the family commutes with relabeling. The slot scan supplies the family and its inverse.

## References

- Truth anchor: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.CayProduct`
- Truth anchor: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.Factors`
- Truth anchor: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.Part`
- Truth anchor: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.Prim`
- Truth anchor: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.PrimitiveWord`
- Truth anchor: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.SurjWord`
- Truth anchor: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.WordProduct`
- Truth anchor: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.exists_natural_primitive_bijection`
- Truth anchor: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.primEquivCayProduct`
- Truth anchor: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.primEquivCayProduct_natural`
- Truth anchor: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.transportPrim`
- Truth anchor: `D5/S3/Combinatorics/Permutation/CayleyWords/PrimitiveDerivative.transportProduct`
