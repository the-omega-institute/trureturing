# Fixed-Block Boolean Compositions

## Abstract

Recover the intrinsic Boolean splits of a fixed-block composition and count its distinct realized functions.

The index type I labels the fixed input blocks X i. Inputs range over the entire Cartesian product. Each first-layer table returns a bit from its own block. An outer table takes all of these bits and returns a value in Y.

For finite types the raw assignment count is |Y| to the power 2^|I| times the product of 2^|X i| over the blocks. This counts every assignment to the inner and outer tables. The realized function count identifies assignments that give the same output at every input.

**Definition 1.1 (Evaluation on the full product).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockBoolean.evaluate`

*Formalization.* `D5/S3/Observer/Separation/FixedBlockBoolean.evaluate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Evaluate each block table on its own input and give the resulting vector of bits to the outer table.

**Definition 1.2 (Realized functions).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockBoolean.Realized`

*Formalization.* `D5/S3/Observer/Separation/FixedBlockBoolean.Realized` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A full-product function is realized if it has some fixed-block Boolean composition. Each function occurs once in this subtype.

**Theorem 1.3 (The intrinsic split of an active block).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockBoolean.active_partition_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockBoolean.active_partition_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Thomas M. A. Fink and Ryan Hannam (2022). *Biological logics are restricted*. DOI: [10.48550/arXiv.2109.12551](https://doi.org/10.48550/arXiv.2109.12551). URL: <https://arxiv.org/abs/2109.12551v2>.

*Commentary.*

Suppose that changing only block i can change an evaluated function. Two values of that block give equal outputs in every setting of the other blocks if and only if the inner bit table gives them equal bits.

Equal bits give equal outer inputs. If the two bits differ, they exhaust the possible bits. Equality for these two block values in every context would then give the same output after any change of block i, contradicting sensitivity.

**Definition 1.4 (Oriented two-class splits).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockBoolean.Split`

*Formalization.* `D5/S3/Observer/Separation/FixedBlockBoolean.Split` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A split is a surjective map from one block to Bool that takes its chosen reference input to false.

**Definition 1.5 (Outer tables sensitive at every coordinate).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockBoolean.Essential`

*Formalization.* `D5/S3/Observer/Separation/FixedBlockBoolean.Essential` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An outer table is essential when changing only any given bit can change its output in some context.

**Definition 1.6 (Reduced parameters).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockBoolean.Data`

*Formalization.* `D5/S3/Observer/Separation/FixedBlockBoolean.Data` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A finite set of active blocks, one oriented split per active block, and an essential outer table on those blocks.

**Definition 1.7 (Evaluation of reduced parameters).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockBoolean.decode`

*Formalization.* `D5/S3/Observer/Separation/FixedBlockBoolean.decode` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Evaluate the oriented splits on their input coordinates and pass those bits to the essential outer table.

**Theorem 1.8 (The recorded support is the true support).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockBoolean.eval_sensitive_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockBoolean.eval_sensitive_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Thomas M. A. Fink and Ryan Hannam (2022). *Biological logics are restricted*. DOI: [10.48550/arXiv.2109.12551](https://doi.org/10.48550/arXiv.2109.12551). URL: <https://arxiv.org/abs/2109.12551v2>.

*Commentary.*

With surjective splits and an essential outer table, a block is sensitive for the evaluation if and only if it belongs to the given set.

Outside the set the block is ignored. Inside the set an outer sensitivity witness can be lifted to input assignments differing only at that block, since every retained split is surjective.

**Definition 1.9 (Unique reduced parameters).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockBoolean.dataEquiv`

*Formalization.* `D5/S3/Observer/Separation/FixedBlockBoolean.dataEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Thomas M. A. Fink and Ryan Hannam (2022). *Biological logics are restricted*. DOI: [10.48550/arXiv.2109.12551](https://doi.org/10.48550/arXiv.2109.12551). URL: <https://arxiv.org/abs/2109.12551v2>.

*Commentary.*

For finite I and a chosen reference input in each X i, evaluation gives an equivalence from reduced parameters to realized functions. The block and output types can be infinite. Singleton blocks contribute no active split. The empty index yields one function per output value. An empty output type yields no function, since the reference inputs give a point in the full product.

A realized function can have infinitely many sensitive blocks if I is infinite, as the identity Boolean-vector function shows. On a promised subset, distinct blocks can be constrained to agree, so changing one block independently may be impossible.

Recover the active blocks from sensitivity of the function. The contextual equivalence of block values recovers each split kernel, and the reference input fixes which class receives false. Thus an unoriented active split is determined up to complementation. Surjectivity onto the whole retained Boolean cube determines the reduced outer table.

Conversely, normalize every active bit of an arbitrary representation and restrict the output to those bits. Equality of the selected bits lets one replace their block inputs while preserving the original bit vector. Then replace all remaining coordinates using the least sensitive support theorem. This proves factorization through the selected bits, with every retained coordinate sensitive.

**Definition 1.10 (Signed count of essential tables).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockBoolean.essentialCount`

*Formalization.* `D5/S3/Observer/Separation/FixedBlockBoolean.essentialCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For n inputs and m output values, sum over j from zero through n the product of (-1)^(n-j), the binomial coefficient choose(n,j), and m^(2^j).

**Theorem 1.11 (Exact count of essential outer tables).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockBoolean.card_essential`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockBoolean.card_essential` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Thomas M. A. Fink and Ryan Hannam (2022). *Biological logics are restricted*. DOI: [10.48550/arXiv.2109.12551](https://doi.org/10.48550/arXiv.2109.12551). URL: <https://arxiv.org/abs/2109.12551v2>.

*Commentary.*

For finite I and finite Y, the cardinality of the essential tables is the signed count evaluated at |I| and |Y|.

The intersection of omissions in a set of bits consists of arbitrary tables on the complementary bits. Apply inclusion-exclusion to the omitted coordinates, then group terms by the number of remaining bits.

**Theorem 1.12 (Exact count of distinct compositions).**

Lean statement: `D5/S3/Observer/Separation/FixedBlockBoolean.card_realized`

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Separation/FixedBlockBoolean.card_realized` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Thomas M. A. Fink and Ryan Hannam (2022). *Biological logics are restricted*. DOI: [10.48550/arXiv.2109.12551](https://doi.org/10.48550/arXiv.2109.12551). URL: <https://arxiv.org/abs/2109.12551v2>.

*Commentary.*

Let the block index, all input blocks and the output type be finite, and choose a reference input in each block. Sum over active sets S the essential outer count at |S| and |Y| times the product over i in S of 2^(|X i|-1)-1. The empty active set counts constant functions.

Take the cardinality of the reduced parameter equivalence. An oriented split has one fixed entry and at least one true entry, which gives the product factors. The scalar Boolean-output case was counted by Fink and Hannam.

## References

- Truth anchor: `D5/S3/Observer/Separation/FixedBlockBoolean.Data`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockBoolean.Essential`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockBoolean.Realized`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockBoolean.Split`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockBoolean.active_partition_iff`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockBoolean.card_essential`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockBoolean.card_realized`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockBoolean.dataEquiv`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockBoolean.decode`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockBoolean.essentialCount`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockBoolean.eval_sensitive_iff`
- Truth anchor: `D5/S3/Observer/Separation/FixedBlockBoolean.evaluate`
- Dependency: [D5/S3/Observer/Separation/CapacitySensitiveSupport](CapacitySensitiveSupport.md)
