# A descent-sign involution for digraph Eulerian polynomials

## Abstract

Last odd prefix reversal gives the descent-sign involution for every finite simple orientation.

Problem 6.3 of Celano, Sieger and Spiro asks for an explicit involution on labelings of an oriented bipartite graph. The fixed labelings must be the inverses of even sequences, and each remaining pair must have opposite descent signs. The construction below works for every orientation of a finite simple graph, including orders zero and one. <https://arxiv.org/pdf/2309.07240v2#page=33> · <https://doi.org/10.5070/C65165026>

**Definition 1.1 (Simple orientation).**

$$\forall (V: Type) (E: \operatorname{Finset}(V \times V)), \operatorname{IsOrientation}(E) \iff \forall a \in E, (a.1 \neq a.2 \land \neg (\operatorname{swap}(a) \in E))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.IsOrientation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The arc set has no loops or antiparallel pairs.

**Definition 1.2 (Original directed descents).**

$$\forall (V: Type) (n: \mathbb{N}) (E: \operatorname{Finset}(V \times V)) (\sigma: V \equiv \operatorname{Fin}(n)), \operatorname{descentCount}(E, \sigma) = \lvert \{a \in E \mid \sigma(a.2) < \sigma(a.1)\} \rvert$$

*Formalization.* `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.descentCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The head has smaller label than the tail. Adding one to the zero-based labels gives the labeling convention of the paper.

**Definition 1.3 (Arcs internal to a prefix).**

$$\forall (V: Type) (n: \mathbb{N}) (E: \operatorname{Finset}(V \times V)) (\sigma: V \equiv \operatorname{Fin}(n)) (k: \mathbb{N}), \operatorname{prefixArcs}(E, \sigma, k) = \{a \in E \mid (\operatorname{val}(\sigma(a.1)) < k \land \operatorname{val}(\sigma(a.2)) < k)\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.prefixArcs` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Both labels must be strictly below the prefix length.

**Definition 1.4 (Vertices of a prefix).**

$$\forall (V: Type) (n: \mathbb{N}) (\rho: \operatorname{Fin}(n) \equiv V) (k: \mathbb{N}), \operatorname{prefixVertices}(\rho, k) = \{\rho(i) \mid i \in \operatorname{Fin}(n), \operatorname{val}(i) < k\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.prefixVertices` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The inverse labeling lists the vertices in increasing order of their labels.

**Definition 1.5 (Induced unordered edges).**

$$\forall (V: Type) (n: \mathbb{N}) [\operatorname{DecidableEq}(V)] (E: \operatorname{Finset}(V \times V)) (\rho: \operatorname{Fin}(n) \equiv V) (k: \mathbb{N}), \operatorname{inducedEdges}(E, \rho, k) = \{\operatorname{symPair}(a.1, a.2) \mid a \in E, (a.1 \in \operatorname{prefixVertices}(\rho, k) \land a.2 \in \operatorname{prefixVertices}(\rho, k))\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.inducedEdges` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The image consists of unordered pairs in Sym2 V with both endpoints in the prefix.

**Definition 1.6 (Even sequences).**

$$\forall (V: Type) (n: \mathbb{N}) [\operatorname{DecidableEq}(V)] (E: \operatorname{Finset}(V \times V)) (\rho: \operatorname{Fin}(n) \equiv V), \operatorname{IsEvenSequence}(E, \rho) \iff \forall (k: \mathbb{N}), 1 \leq k \implies k \leq n \implies \operatorname{Even}(\lvert \operatorname{inducedEdges}(E, \rho, k) \rvert)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.IsEvenSequence` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

In Definition 1.3, every positive prefix through the full order induces an even number of edges. <https://arxiv.org/pdf/2309.07240v2#page=3>

**Theorem 1.7 (Counting unordered edges by arcs).**

$$\forall (V: Type) (n: \mathbb{N}) [\operatorname{DecidableEq}(V)] (E: \operatorname{Finset}(V \times V)) (\sigma: V \equiv \operatorname{Fin}(n)) (k: \mathbb{N}), \operatorname{IsOrientation}(E) \implies \lvert \operatorname{inducedEdges}(E, \sigma^{-1}, k) \rvert = \lvert \operatorname{prefixArcs}(E, \sigma, k) \rvert$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.inducedEdges_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The only possible collision between distinct arcs would be an antiparallel pair.

**Definition 1.8 (Reversal of a label).**

$$\forall (n: \mathbb{N}) (k: \mathbb{N}) (i: \operatorname{Fin}(n)), (((\operatorname{val}(i) < k \land k \leq n) \implies \operatorname{val}(\operatorname{reverseIndex}(k, i)) = k - 1 - \operatorname{val}(i)) \land (\neg (\operatorname{val}(i) < k \land k \leq n) \implies \operatorname{reverseIndex}(k, i) = i))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.reverseIndex` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The reverse rank is a natural number. The map is the identity on the suffix and whenever the requested length exceeds the order.

**Definition 1.9 (Reversal of a labeling prefix).**

$$\forall (V: Type) (n: \mathbb{N}) (k: \mathbb{N}) (\sigma: V \equiv \operatorname{Fin}(n)), \operatorname{reversePrefix}(k, \sigma) = \operatorname{reverseIndex}(k) \circ \sigma$$

*Formalization.* `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.reversePrefix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The composition is the actual bijection with the reversed labels.

**Theorem 1.10 (Reversal in inverse order).**

$$\forall (V: Type) (n: \mathbb{N}) (k: \mathbb{N}) (\sigma: V \equiv \operatorname{Fin}(n)) (i: \operatorname{Fin}(n)), \operatorname{reversePrefix}(k, \sigma)^{-1}(i) = \sigma^{-1}(\operatorname{reverseIndex}(k, i))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.reversePrefix_symm_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The same label reversal gives the inverse map on positions.

**Definition 1.11 (Odd prefix lengths).**

$$\forall (V: Type) (n: \mathbb{N}) (E: \operatorname{Finset}(V \times V)) (\sigma: V \equiv \operatorname{Fin}(n)), \operatorname{oddPrefixes}(E, \sigma) = \{k \in \operatorname{range}(n + 1) \mid \operatorname{mod}(\lvert \operatorname{prefixArcs}(E, \sigma, k) \rvert, 2) = 1\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.oddPrefixes` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The range contains zero through the full order. The empty prefix has even size.

**Definition 1.12 (Last odd prefix length).**

$$\forall (V: Type) (n: \mathbb{N}) (E: \operatorname{Finset}(V \times V)) (\sigma: V \equiv \operatorname{Fin}(n)), \operatorname{lastOddPrefix}(E, \sigma) = \operatorname{max}(\{0\} \cup \operatorname{oddPrefixes}(E, \sigma))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.lastOddPrefix` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Adjoining zero makes the maximum defined for every labeling.

**Theorem 1.13 (The odd prefix criterion).**

$$\forall (V: Type) (n: \mathbb{N}) [\operatorname{DecidableEq}(V)] (E: \operatorname{Finset}(V \times V)) (\sigma: V \equiv \operatorname{Fin}(n)) (k: \mathbb{N}), \operatorname{IsOrientation}(E) \implies (k \in \operatorname{oddPrefixes}(E, \sigma) \iff (1 \leq k \land k \leq n \land \operatorname{Odd}(\lvert \operatorname{inducedEdges}(E, \sigma^{-1}, k) \rvert)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.mem_oddPrefixes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For an orientation, a positive prefix is eligible exactly when its unordered edge count is odd.

**Theorem 1.14 (The chosen length survives reversal).**

$$\forall (V: Type) (n: \mathbb{N}) (E: \operatorname{Finset}(V \times V)) (\sigma: V \equiv \operatorname{Fin}(n)), \operatorname{lastOddPrefix}(E, \operatorname{reversePrefix}(\operatorname{lastOddPrefix}(E, \sigma), \sigma)) = \operatorname{lastOddPrefix}(E, \sigma)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.lastOddPrefix_reverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The selected prefix and all longer prefixes retain their vertex sets. A longer eligible prefix after reversal would have been eligible before it.

**Definition 1.15 (Reversal of the last odd prefix).**

$$\forall (V: Type) (n: \mathbb{N}) (E: \operatorname{Finset}(V \times V)) (\sigma: V \equiv \operatorname{Fin}(n)), \operatorname{lastOddPrefixReversal}(E, \sigma) = \operatorname{reversePrefix}(\operatorname{lastOddPrefix}(E, \sigma), \sigma)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.lastOddPrefixReversal` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Reversing length zero gives the identity when there is no odd prefix.

**Theorem 1.16 (The reversal is an involution).**

$$\forall (V: Type) (n: \mathbb{N}) (E: \operatorname{Finset}(V \times V)), (\forall (\sigma: V \equiv \operatorname{Fin}(n)), \operatorname{lastOddPrefixReversal}(E, \operatorname{lastOddPrefixReversal}(E, \sigma)) = \sigma)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.lastOddPrefixReversal_involutive` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both applications select the same length, and reversing twice restores every label.

**Theorem 1.17 (Descent counts before and after reversal).**

$$\forall (V: Type) (n: \mathbb{N}) (E: \operatorname{Finset}(V \times V)) (\sigma: V \equiv \operatorname{Fin}(n)) (k: \mathbb{N}), \operatorname{IsOrientation}(E) \implies k \leq n \implies \operatorname{descentCount}(E, \operatorname{reversePrefix}(k, \sigma)) + \operatorname{descentCount}(E, \sigma) = \lvert \operatorname{prefixArcs}(E, \sigma, k) \rvert + 2 \cdot \lvert \{a \in E \mid (\neg ((\operatorname{val}(\sigma(a.1)) < k \land \operatorname{val}(\sigma(a.2)) < k)) \land \sigma(a.2) < \sigma(a.1))\} \rvert$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.descentCount_reverse_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Exactly one of the two labelings counts each internal arc as a descent. Each external or crossing arc keeps its descent status.

**Theorem 1.18 (An odd internal count reverses parity).**

$$\forall (V: Type) (n: \mathbb{N}) (E: \operatorname{Finset}(V \times V)) (\sigma: V \equiv \operatorname{Fin}(n)) (k: \mathbb{N}), \operatorname{IsOrientation}(E) \implies k \leq n \implies \operatorname{mod}(\lvert \operatorname{prefixArcs}(E, \sigma, k) \rvert, 2) = 1 \implies \operatorname{mod}(\operatorname{descentCount}(E, \operatorname{reversePrefix}(k, \sigma)), 2) = 1 - \operatorname{mod}(\operatorname{descentCount}(E, \sigma), 2)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.descentCount_reverse_parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reducing the descent-sum identity modulo two removes the contribution from the unchanged descents.

**Theorem 1.19 (The fixed labelings).**

$$\forall (V: Type) (n: \mathbb{N}) [\operatorname{DecidableEq}(V)] (E: \operatorname{Finset}(V \times V)) (\sigma: V \equiv \operatorname{Fin}(n)), \operatorname{IsOrientation}(E) \implies (\operatorname{lastOddPrefixReversal}(E, \sigma) = \sigma \iff \operatorname{IsEvenSequence}(E, \sigma^{-1}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.fixed_iff_evenSequence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The selected length is zero exactly when the inverse order is even. A positive selected length changes descent parity and therefore changes the labeling.

**Theorem 1.20 (Parity at every nonfixed labeling).**

$$\forall (V: Type) (n: \mathbb{N}) (E: \operatorname{Finset}(V \times V)) (\sigma: V \equiv \operatorname{Fin}(n)), \operatorname{IsOrientation}(E) \implies \operatorname{lastOddPrefixReversal}(E, \sigma) \neq \sigma \implies \operatorname{mod}(\operatorname{descentCount}(E, \operatorname{lastOddPrefixReversal}(E, \sigma)), 2) = 1 - \operatorname{mod}(\operatorname{descentCount}(E, \sigma), 2)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.lastOddPrefixReversal_descent_parity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every nonfixed labeling has a nonzero selected length with an odd internal arc count.

**Theorem 1.21 (Opposite descent signs).**

$$\forall (V: Type) (n: \mathbb{N}) (E: \operatorname{Finset}(V \times V)) (\sigma: V \equiv \operatorname{Fin}(n)), \operatorname{IsOrientation}(E) \implies \operatorname{lastOddPrefixReversal}(E, \sigma) \neq \sigma \implies (-1: \mathbb{Z})^{\operatorname{descentCount}(E, \sigma)} = -((-1: \mathbb{Z})^{\operatorname{descentCount}(E, \operatorname{lastOddPrefixReversal}(E, \sigma))})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.sign_reversing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Powers of minus one in the integers depend only on descent parity.

**Theorem 1.22 (The involution with the required fixed points and signs).**

$$\forall (V: Type) (n: \mathbb{N}) [\operatorname{DecidableEq}(V)] (E: \operatorname{Finset}(V \times V)), \operatorname{IsOrientation}(E) \implies ((\forall (\sigma: V \equiv \operatorname{Fin}(n)), \operatorname{lastOddPrefixReversal}(E, \operatorname{lastOddPrefixReversal}(E, \sigma)) = \sigma) \land (\forall (\sigma: V \equiv \operatorname{Fin}(n)), \operatorname{lastOddPrefixReversal}(E, \sigma) = \sigma \iff \operatorname{IsEvenSequence}(E, \sigma^{-1})) \land (\forall (\sigma: V \equiv \operatorname{Fin}(n)), \operatorname{lastOddPrefixReversal}(E, \sigma) \neq \sigma \implies (-1: \mathbb{Z})^{\operatorname{descentCount}(E, \sigma)} = -((-1: \mathbb{Z})^{\operatorname{descentCount}(E, \operatorname{lastOddPrefixReversal}(E, \sigma))})))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.problem_6_3` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The explicitly defined reversal is the witness. The three conclusions give involutivity, the exact fixed-point predicate on inverse labelings, and sign reversal at every nonfixed labeling.

**Theorem 1.23 (An empty choice set).**

$$\forall (V: Type) (n: \mathbb{N}) (E: \operatorname{Finset}(V \times V)) (\sigma: V \equiv \operatorname{Fin}(n)), \operatorname{oddPrefixes}(E, \sigma) = \varnothing \implies (\operatorname{lastOddPrefix}(E, \sigma) = 0 \land \operatorname{lastOddPrefixReversal}(E, \sigma) = \sigma)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.no_odd_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The adjoined zero is then the only candidate length.

**Theorem 1.24 (Orders zero and one).**

$$\forall (V: Type) (n: \mathbb{N}) [\operatorname{DecidableEq}(V)] (E: \operatorname{Finset}(V \times V)) (\sigma: V \equiv \operatorname{Fin}(n)), \operatorname{IsOrientation}(E) \implies n \leq 1 \implies (E = \varnothing \land \operatorname{lastOddPrefix}(E, \sigma) = 0 \land \operatorname{lastOddPrefixReversal}(E, \sigma) = \sigma \land \operatorname{IsEvenSequence}(E, \sigma^{-1}))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.order_at_most_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A loopless arc would need two distinct labels.

**Theorem 1.25 (An odd total arc count reverses the entire order).**

$$\forall (V: Type) (n: \mathbb{N}) (E: \operatorname{Finset}(V \times V)) (\sigma: V \equiv \operatorname{Fin}(n)), \operatorname{mod}(\lvert E \rvert, 2) = 1 \implies (\operatorname{lastOddPrefix}(E, \sigma) = n \land (\forall (v: V), \operatorname{val}(\operatorname{lastOddPrefixReversal}(E, \sigma)(v)) = n - 1 - \operatorname{val}(\sigma(v))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.full_reversal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The full prefix contains every arc, so an odd total count makes the full length the maximum.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.IsEvenSequence`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.IsOrientation`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.descentCount`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.descentCount_reverse_parity`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.descentCount_reverse_sum`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.fixed_iff_evenSequence`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.full_reversal`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.inducedEdges`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.inducedEdges_card`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.lastOddPrefix`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.lastOddPrefixReversal`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.lastOddPrefixReversal_descent_parity`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.lastOddPrefixReversal_involutive`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.lastOddPrefix_reverse`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.mem_oddPrefixes`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.no_odd_prefix`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.oddPrefixes`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.order_at_most_one`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.prefixArcs`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.prefixVertices`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.problem_6_3`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.reverseIndex`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.reversePrefix`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.reversePrefix_symm_apply`
- Truth anchor: `D5/S3/Combinatorics/Graph/Eulerian/OriginalDescentInvolution.sign_reversing`
