# Uniform sparse reconstruction from two anchors

## Abstract

Uniform sparse reconstruction from two anchors

**Definition 1.1 (The terminal anchor determinant).**

Lean statement: `D5/S3/Arith/Lattices/Golay/TwoAnchorInverse.delta`

*Formalization.* `D5/S3/Arith/Lattices/Golay/TwoAnchorInverse.delta` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Over an arbitrary field put Delta=(a-b)^2+4b^2. The two terminal rows act by F0=((a-b,2b),(-2b,a-b)). No characteristic-zero hypothesis is imposed on the uniform reconstruction.

**Definition 1.2 (Invert the two anchors first).**

Lean statement: `D5/S3/Arith/Lattices/Golay/TwoAnchorInverse.anchorInverse`

*Formalization.* `D5/S3/Arith/Lattices/Golay/TwoAnchorInverse.anchorInverse` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Given anchor measurements u,v, the recovered coordinates are ((a-b)u-2bv)/Delta and (2bu+(a-b)v)/Delta. This is an explicit algebraic inverse of F0.

**Definition 1.3 (The typed exterior coefficient measurements).**

Lean statement: `D5/S3/Arith/Lattices/Golay/TwoAnchorInverse.forward`

*Formalization.* `D5/S3/Arith/Lattices/Golay/TwoAnchorInverse.forward` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

There are 2m-2 ordinary groups. A group has two terminal anchor coordinates, a singleton exactly when its index is even, and two coordinates for every later nonterminal frame. The pair type requires floor(t/2)<c<m-1. The singleton measurement is ax+ell. A later pair has measurements ax+by+ell and -bx+by+ell, where ell is the common final-frame contribution. The one final measurement is a times the final coefficient, minus a times the first group's first anchor coefficient, minus b times the second group's first anchor coefficient. TwoAnchorLeech checks the row and column indexing against the original six-tetrad literal support family.

**Definition 1.4 (The sparse reconstruction formula).**

Lean statement: `D5/S3/Arith/Lattices/Golay/TwoAnchorInverse.inverse`

*Formalization.* `D5/S3/Arith/Lattices/Golay/TwoAnchorInverse.inverse` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Recover both anchors of each group with F0 inverse and put ell=(a,b) dot the recovered anchors. The singleton is (u-ell)/a. Each later pair is u-v and u+(a/b)v-ell/b. Finally recover w/a plus the first group's first anchor plus (b/a) times the second group's first anchor. Divisions by b occur only in the later-pair constructor, whose type is empty for m=2.

**Theorem 1.5 (Left inverse in every dimension).**

Lean statement: `D5/S3/Arith/Lattices/Golay/TwoAnchorInverse.inverse_forward`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/TwoAnchorInverse.inverse_forward` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every field, m at least two, a+b=1, nonzero a and Delta, and either m=2 or nonzero b, reconstruction after measurement is the identity on every coefficient vector. The proof eliminates the anchors, singleton and pairs, then the final coupling. It is a symbolic proof for unbounded m, with no finite inverse certificates.

**Theorem 1.6 (Right inverse on arbitrary measurements).**

Lean statement: `D5/S3/Arith/Lattices/Golay/TwoAnchorInverse.forward_inverse`

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Lattices/Golay/TwoAnchorInverse.forward_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under exactly the same hypotheses, measuring the reconstructed vector returns every original measurement. In particular arbitrary measurements are attainable, and m=2 permits b=0.

**Definition 1.7 (The resulting linear equivalence).**

Lean statement: `D5/S3/Arith/Lattices/Golay/TwoAnchorInverse.equiv`

*Formalization.* `D5/S3/Arith/Lattices/Golay/TwoAnchorInverse.equiv` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The forward measurements form a linear equivalence of the full typed coefficient space with the measurement space. Its inverse function is precisely the displayed sparse reconstruction. The source does not assert a determinant formula or a sharp complex norm; these are separate quantitative claims. Physical probe scalar factors and the Fock metric require their own normalization bridges.

## References

- Truth anchor: `D5/S3/Arith/Lattices/Golay/TwoAnchorInverse.anchorInverse`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/TwoAnchorInverse.delta`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/TwoAnchorInverse.equiv`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/TwoAnchorInverse.forward`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/TwoAnchorInverse.forward_inverse`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/TwoAnchorInverse.inverse`
- Truth anchor: `D5/S3/Arith/Lattices/Golay/TwoAnchorInverse.inverse_forward`
