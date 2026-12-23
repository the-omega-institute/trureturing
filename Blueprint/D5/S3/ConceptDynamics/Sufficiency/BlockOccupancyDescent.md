# Block Occupancy Descent

## Abstract

Classify linear updates that descend through existential block occupancy.

**Definition 1.1 (Existential block occupancy).**

$$(P\left(x\right))_{j} = 1 \Leftrightarrow x_{j} \neq 0$$

*Formalization.* `D5/S3/ConceptDynamics/Sufficiency/BlockOccupancyDescent.occupancy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A block is occupied when at least one coordinate is nonzero.

**Theorem 1.2 (Zero rows and invertible single-block copies).**

$$\begin{aligned}(\exists g: B \to B, P \circ T = g \circ P)\\\Leftrightarrow \forall j \in I, (\forall x, (T\left(x\right))_{j} = 0) \lor\\(\exists i \in I, \exists L \in \operatorname{GL}\left(V\right), \forall x, (T\left(x\right))_{j} = L\left(x_{i}\right))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/BlockOccupancyDescent.descends_iff_zero_or_invertible_copy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let I be any finite index set, m a natural number at least two, and V the space of binary vectors of width m. The fine update T is any linear endomorphism of the product of these blocks, including singular maps. P is existential block occupancy and B is the space of Boolean summaries indexed by I.

Within one output row, each restriction to one input block is zero or injective because all nonzero vectors in that input block have the same occupancy. Injectivity is equivalent to bijectivity on V.

Two bijective restrictions allow two inputs with the same occupied blocks, one giving cancellation in the row and the other giving a nonzero value. Equality on single-block inputs determines the whole linear row. Conversely, a zero row or an invertible copy determines its output bit from the input occupancy.

At width one, the occupancy readout is bijective. The two-block map sending (a, b) to (a + b, 0) descends and its first row depends on both input blocks.

Finiteness lets the single-block restrictions determine the whole row. For an infinite index set, a nonprincipal ultrafilter selects the unique value in the finite block space whose preimage belongs to the ultrafilter. Repeating this linear limit in every output row gives a descended update because the zero test is membership of the zero-block set in the ultrafilter. Its rows vanish on single-block inputs and preserve nonzero constant inputs (written example).

## References

- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/BlockOccupancyDescent.descends_iff_zero_or_invertible_copy`
- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/BlockOccupancyDescent.occupancy`
