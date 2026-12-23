# Full Block Occupancy Descent

## Abstract

Classify linear updates that descend through the test of equality to a nonzero block.

**Definition 1.1 (Occupancy at the target block).**

$$(\left(U_{a}\right)\left(x\right))_{j} = 1 \Leftrightarrow x_{j} = a$$

*Formalization.* `D5/S3/ConceptDynamics/Sufficiency/FullBlockOccupancyDescent.targetOccupancy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The bit for a block is set exactly when the block equals the chosen target a.

**Theorem 1.2 (Rows that avoid the target and invertible copies fixing the target).**

$$\begin{aligned}(\exists g: B \to B, U_{a} \circ T = g \circ U_{a})\\\Leftrightarrow \forall j \in I, (\forall x, (T\left(x\right))_{j} \neq a) \lor\\(\exists i \in I, \exists L \in \operatorname{GL}\left(V\right), L\left(a\right) = a \land (\forall x, (T\left(x\right))_{j} = L\left(x_{i}\right)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Sufficiency/FullBlockOccupancyDescent.descends_iff_avoids_target_or_invertible_copy` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a finite index set I, a binary block space V of width m at least two, and a nonzero target a in V. The update T is any linear endomorphism of the product. The summary space B consists of all Boolean patterns on I. For the all-ones target, the summary U tests full occupancy in each block.

Suppose a row reaches a. If an input block in that state differs from a, any difference of two vectors distinct from a varies that input within the same occupancy fiber. Every vector is such a difference at width at least two, so the restriction to that block is zero. A nonzero restriction must then be injective, since a nonzero kernel vector would give a reaching state with a non-full input.

Two invertible restrictions admit canceling nonzero changes, again producing a reaching state with a non-full active input. Finiteness determines the whole row from its block restrictions. The one remaining copy fixes a. Conversely, an avoiding row gives a constant zero bit and an invertible copy fixing a gives the corresponding input bit.

At width one with a equal to one, the Boolean readout is bijective. On two blocks, (s, t) mapping to (s + t, 0) reaches the target in a row that depends on both inputs.

At target zero, the zero update descends, reaches the target, and has no invertible row on a nonempty index set. On an infinite index set, an ultrafilter limit in the finite block space gives a linear row whose target test depends only on the set of full blocks. With a nonprincipal ultrafilter the row kills each single-block input and preserves constant inputs (written examples).

## References

- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/FullBlockOccupancyDescent.descends_iff_avoids_target_or_invertible_copy`
- Truth anchor: `D5/S3/ConceptDynamics/Sufficiency/FullBlockOccupancyDescent.targetOccupancy`
