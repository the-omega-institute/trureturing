# Weights of pendant theta vertex selections

## Abstract

The weighted sum over actual vertex subsets with both terminals and a crossed path factors by the terminal leaves and path choices.

**Theorem 1.1 (Exact sum over selected subsets).**

$$\forall n\in\mathbb{N}, z\in\mathbb{C},\quad\sum_{S\in\mathcal{A}_{n}} z^{|S|}=z^{2}(1+z)^{2}((1+z)^{2n}-(1+2z)^{n})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/PendantTheta/SelectionWeights.sum_selected_weights` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a natural number n, the vertex labels form the disjoint sum of Fin 4 and Fin n × Bool. The four left labels are the two terminals 0 and 1 and the two leaves 2 and 3. The right labels (i, false) and (i, true) are the two internal vertices of path i.

Aₙ is the family of actual subsets of these labels that contain both terminals and, for some i in Fin n, both internal vertices of path i. Each subset S has weight z to the power |S|, where z is any complex number. If n is zero the selection condition is impossible, so the sum is zero.

Splitting a subset into its left labels and its path fibers preserves the sum of the cardinalities. The mandatory terminals and two optional leaves give weight z²(1+z)². Each path has four subsets with total weight (1+z)². The three choices that omit at least one internal vertex have total weight 1+2z. The path choices multiply independently. Subtracting the weight of selections with no full path leaves exactly the selections with at least one full path.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/PendantTheta/SelectionWeights.sum_selected_weights`
