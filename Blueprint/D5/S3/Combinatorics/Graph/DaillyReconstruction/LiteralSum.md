# The Full Composition Multiset and the Printed Aggregate

## Abstract

On the Dailly family the full multiset determines all labels, while the printed single aggregate admits a binary collision between nonisomorphic labelings.

Definition 1 of Dailly and Lehtilä gives the full composition multiset M(G), the individual vectors S_t(G), and their single sum S(G). Definition 2 uses M(G) for ordinary reconstructability and the printed S(G) for sum-reconstructability. A composition's size is the sum of its symbol counts, so M(G) yields every S_t(G) by size filtering and coordinatewise addition.

**Definition 1.1 (The single printed sum).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.printedSumComposition`

*Formalization.* `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.printedSumComposition` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Antoine Dailly, Tuomo Lehtilä (2025). *Reconstructing graphs with subgraph compositions*. URL: <https://arxiv.org/pdf/2504.00169v1>.

*Commentary.*

For a finite vertex type, graph G, labeling f and symbol a, add the a-coordinate of every query S_t for t from 1 through |V(G)|.

**Definition 1.2 (A binary labeling with one A).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.singleA`

*Formalization.* `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.singleA` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Antoine Dailly, Tuomo Lehtilä (2025). *Reconstructing graphs with subgraph compositions*. URL: <https://arxiv.org/pdf/2504.00169v1>.

*Commentary.*

The distinguished vertex r is labeled true, representing A. Every other vertex is labeled false, representing B.

**Definition 1.3 (Connected induced sets through a vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.connectedThrough`

*Formalization.* `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.connectedThrough` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Antoine Dailly, Tuomo Lehtilä (2025). *Reconstructing graphs with subgraph compositions*. URL: <https://arxiv.org/pdf/2504.00169v1>.

*Commentary.*

Filter all finite vertex sets by containment of r and connectedness of the induced graph.

**Theorem 1.4 (The single-symbol count is rooted incidence).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.printedSumComposition_singleA_eq_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.printedSumComposition_singleA_eq_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Antoine Dailly, Tuomo Lehtilä (2025). *Reconstructing graphs with subgraph compositions*. URL: <https://arxiv.org/pdf/2504.00169v1>.

*Commentary.*

For any simple graph on a finite vertex type and any vertex r, the A-coordinate of the printed sum for singleA(r) is the cardinality of connectedThrough(G,r). Each such set has one copy of A.

**Theorem 1.5 (Order queries under isomorphism).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.sumComposition_iso`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.sumComposition_iso` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Antoine Dailly, Tuomo Lehtilä (2025). *Reconstructing graphs with subgraph compositions*. URL: <https://arxiv.org/pdf/2504.00169v1>.

*Commentary.*

For finite simple graphs G and H, an isomorphism e from G to H, a labeling f of G into any symbol type, every natural order and every symbol, the source query equals the target query for f composed with e inverse. The isomorphism carries induced connected vertex sets bijectively and preserves their sizes and transported symbol counts.

**Definition 1.6 (The composition multiset).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.compositionMultiset`

*Formalization.* `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.compositionMultiset` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Antoine Dailly, Tuomo Lehtilä (2025). *Reconstructing graphs with subgraph compositions*. URL: <https://arxiv.org/pdf/2504.00169v1>.

*Commentary.*

For any finite vertex type and any symbol type, take the multiset of symbol-count functions obtained from the connected induced vertex sets. A composition occurs with its full multiplicity.

**Theorem 1.7 (Recovering each order query).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.sumComposition_eq_of_compositionMultiset_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.sumComposition_eq_of_compositionMultiset_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Antoine Dailly, Tuomo Lehtilä (2025). *Reconstructing graphs with subgraph compositions*. URL: <https://arxiv.org/pdf/2504.00169v1>.

*Commentary.*

For a finite graph and finite alphabet, equality of the full composition multisets of two labelings implies equality of each natural-order query at every symbol. Filtering by the sum of the symbol counts selects precisely the sets of that order.

**Theorem 1.8 (Ordinary reconstruction for every m).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.dailly_compositionMultiset_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.dailly_compositionMultiset_injective` (`✓ std3`). ∎

*Resolves.* `Problems/dailly-lehtila-2025-subdivided-star-reconstruction` (proved) by `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.dailly_compositionMultiset_injective`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"dailly-lehtila-2025-subdivided-star-reconstruction","declaration_gid":"D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.dailly_compositionMultiset_injective","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Antoine Dailly, Tuomo Lehtilä (2025). *Reconstructing graphs with subgraph compositions*. URL: <https://arxiv.org/pdf/2504.00169v1>.

*Commentary.*

For every natural m and each finite alphabet, the map from labelings of S_{1,4,20m+7} to their full composition multiset is injective. The recovered order queries invoke size-indexed reconstruction, giving equality on the fixed vertex set and hence a label-preserving identity isomorphism.

**Theorem 1.9 (Total incidence from the rooted polynomial).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.eval_one_incidencePolynomial_eq_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.eval_one_incidencePolynomial_eq_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Antoine Dailly, Tuomo Lehtilä (2025). *Reconstructing graphs with subgraph compositions*. URL: <https://arxiv.org/pdf/2504.00169v1>.

*Commentary.*

For every finite spider and root r, evaluating its incidence polynomial at 1 gives the cardinality of connectedThrough(spider(L),r) as an integer. Each monomial evaluates to one.

**Theorem 1.10 (Rooted total on an arbitrary arm).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.printedSumComposition_singleA_arm`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.printedSumComposition_singleA_arm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Antoine Dailly, Tuomo Lehtilä (2025). *Reconstructing graphs with subgraph compositions*. URL: <https://arxiv.org/pdf/2504.00169v1>.

*Commentary.*

For a finite arm index type with decidable equality, place A at index i on arm a. The printed A-count is (i.val+1 plus the product of L(b)+1 over b distinct from a) times (L(a)−i.val). The two terms count the center-free intervals and the independent prefixes of the center-containing sets.

**Theorem 1.11 (The long-arm A-count).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.dailly_printedSumComposition_singleA`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.dailly_printedSumComposition_singleA` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Antoine Dailly, Tuomo Lehtilä (2025). *Reconstructing graphs with subgraph compositions*. URL: <https://arxiv.org/pdf/2504.00169v1>.

*Commentary.*

For every natural m, put ℓ=20m+7. At every distance p with 1 ≤ p ≤ ℓ on the long arm, the A-coordinate of the printed aggregate for a single A there is (p+10)(ℓ−p+1). The factor 10 is the product of the two shorter arms' prefix counts.

**Theorem 1.12 (Two positions yield the same printed vector).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.dailly_literal_collision`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.dailly_literal_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Antoine Dailly, Tuomo Lehtilä (2025). *Reconstructing graphs with subgraph compositions*. URL: <https://arxiv.org/pdf/2504.00169v1>.

*Commentary.*

For every natural m with m ≥ 1, put A at distance 1 in one labeling and at distance ℓ−10 in the other. Both A-counts are 11ℓ, and both B-counts agree because the sum of the two coordinates counts all vertex incidences. The two printed vectors are equal.

**Theorem 1.13 (The colliding labelings are nonisomorphic).**

Lean statement: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.dailly_literal_no_label_iso`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.dailly_literal_no_label_iso` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Antoine Dailly, Tuomo Lehtilä (2025). *Reconstructing graphs with subgraph compositions*. URL: <https://arxiv.org/pdf/2504.00169v1>.

*Commentary.*

For every natural m with m ≥ 1, there is no automorphism e of the same spider for which the first witness label at every v equals the second witness label at e(v). Transport would equate all size queries, so their injectivity would equate the labelings. But their unique A-vertices have distinct arm indices 0 and ℓ−11. Equivalently, the distinct distances from the unique trivalent center exclude a label-preserving automorphism.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.compositionMultiset`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.connectedThrough`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.dailly_compositionMultiset_injective`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.dailly_literal_collision`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.dailly_literal_no_label_iso`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.dailly_printedSumComposition_singleA`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.eval_one_incidencePolynomial_eq_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.printedSumComposition`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.printedSumComposition_singleA_arm`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.printedSumComposition_singleA_eq_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.singleA`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.sumComposition_eq_of_compositionMultiset_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum.sumComposition_iso`
- Dependency: [D5/S3/Combinatorics/Graph/DaillyReconstruction/SumComposition](SumComposition.md)
