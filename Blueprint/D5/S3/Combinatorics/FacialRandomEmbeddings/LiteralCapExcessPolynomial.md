# Exact excess polynomial and monotone cap-count likelihood

## Abstract

Exact excess polynomial and monotone cap-count likelihood

**Theorem 1.1 (The true flag inventory resolves excess and collision-free support).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.local_flag_excess`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.local_flag_excess` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Read the protected finite mark table. Cap flags have excess zero; noncap flags contribute 14, 8, 16, 8 at excesses zero, one, two, five. The collision-free restriction retains only the first two terms.

**Theorem 1.2 (Excess coefficients count original physical signed words).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.excessPolynomial_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.excessPolynomial_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The actual cyclic two-cap gluing identity is used to identify physical total marks with a literal sum. Both physical and collision-free masks are counted exactly.

**Theorem 1.3 (Exact extra-cap count law on the protected original carrier).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.cap_count_polynomial`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.cap_count_polynomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Partition the actual word fibre by its unpinned cap set; the powerset of a fixed cardinality yields the binomial prefactor. The coefficient formula is exact on every absolute count.

**Theorem 1.4 (The relative count likelihood decomposes into fixed collision multiplicities).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.classSum_eq_ratio`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.classSum_eq_ratio` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Resolve the mark-three and mark-six counts; normalize by the collision-free coefficient and cancel the exact inventory powers. The summation domain depends only on total excess, not the number of noncap sites.

**Theorem 1.5 (The actual physical versus collision-free cap likelihood ratio strictly increases).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.actual_count_ratio_increasing`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.actual_count_ratio_increasing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The multinomial recurrence compares each collision class, and the class with one mark-three site has a strictly monotone contribution for every excess at least two. This is an exact statement across the shared count support, not an approximation.

**Theorem 1.6 (The normalized actual common reconstruction threshold strictly decreases).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.literal_count_threshold_strict`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.literal_count_threshold_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Multiplying the literal fibre likelihood by the ratio of total supports gives the normalized probability likelihood. Its reciprocal one-plus transform is strictly antitone, identifying the single count threshold of the finite primal-dual decoder.

**Theorem 1.7 (The literal threshold is exactly the conditional minimax breakpoint).**

Lean statement: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.literal_threshold_is_decoder_breakpoint`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.literal_threshold_is_decoder_breakpoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On a shared count with nonzero conditional loss the two distance factors cancel. The explicit normalized integer-count ratio is the same threshold used in the original attained primal-dual minimax problem.

## References

- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.actual_count_ratio_increasing`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.cap_count_polynomial`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.classSum_eq_ratio`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.excessPolynomial_card`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.literal_count_threshold_strict`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.literal_threshold_is_decoder_breakpoint`
- Truth anchor: `D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCapExcessPolynomial.local_flag_excess`
- Dependency: [D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralCollisionCountGain](LiteralCollisionCountGain.md)
