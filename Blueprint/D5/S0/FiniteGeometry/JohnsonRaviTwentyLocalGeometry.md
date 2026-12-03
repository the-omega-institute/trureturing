# Directional loss in the unique partial fiber

## Abstract

Directional loss in the unique partial fiber

**Theorem 1.1 (Small loss forces the shift to preserve the fiber).**

$$\forall P: Type, \forall W: Type, \forall groupP: \operatorname{AddCommGroup}\left(P\right), \forall finiteP: \operatorname{Fintype}\left(P\right), \forall decEqP: \operatorname{DecidableEq}\left(P\right), \forall groupW: \operatorname{AddCommGroup}\left(W\right), \forall decEqW: \operatorname{DecidableEq}\left(W\right), \forall B: \operatorname{Finset}\left(P \times W\right), \forall w: W, \forall d: P \times W, \forall q: \mathbb{N}, (\forall v: W, v \neq w \implies \operatorname{Fiber}\left(B, v\right) = \emptyset \lor \operatorname{Fiber}\left(B, v\right) = Univ) \land (\operatorname{card}\left(B\right) - \operatorname{Overlap}\left(B, d\right)) \leq q \land q < \operatorname{card}\left(\operatorname{Fiber}\left(B, w\right)\right) \land q + \operatorname{card}\left(\operatorname{Fiber}\left(B, w\right)\right) < \operatorname{card}\left(P\right) \implies \operatorname{snd}\left(d\right) = 0$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.stays_in_unique_partial_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fiber(B,w) consists of the first coordinates of the points of B with second coordinate w. The empty set and Univ are the two extreme fibers. Loss is cardinality minus overlap under the shift. A shift to either extreme would lose more than q in one of the two directions.

**Theorem 1.2 (All loss is in the partial fiber).**

$$\forall P: Type, \forall W: Type, \forall groupP: \operatorname{AddCommGroup}\left(P\right), \forall finiteP: \operatorname{Fintype}\left(P\right), \forall decEqP: \operatorname{DecidableEq}\left(P\right), \forall groupW: \operatorname{AddCommGroup}\left(W\right), \forall decEqW: \operatorname{DecidableEq}\left(W\right), \forall finiteW: \operatorname{Fintype}\left(W\right), \forall B: \operatorname{Finset}\left(P \times W\right), \forall w: W, \forall d: P, (\forall v: W, v \neq w \implies \operatorname{Fiber}\left(B, v\right) = \emptyset \lor \operatorname{Fiber}\left(B, v\right) = Univ) \implies (\operatorname{card}\left(B\right) - \operatorname{Overlap}\left(B, (d , 0)\right)) = (\operatorname{card}\left(\operatorname{Fiber}\left(B, w\right)\right) - \operatorname{Overlap}\left(\operatorname{Fiber}\left(B, w\right), d\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.loss_eq_unique_partial_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A shift (d,0) preserves every second coordinate. Empty and full fibers each contribute zero.

**Theorem 1.3 (Total directional loss is the triple-count deficit).**

$$\forall G: Type, \forall add: \operatorname{Add}\left(G\right), \forall decEq: \operatorname{DecidableEq}\left(G\right), \forall A , B: \operatorname{Finset}\left(G\right), \sum_{d \in A} ((\operatorname{card}\left(B\right) - \operatorname{Overlap}\left(B, d\right))) = (\operatorname{card}\left(A\right) \cdot \operatorname{card}\left(B\right) - \operatorname{CountTriples}\left(A, B\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.sum_losses_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Overlap counts points b of B with d+b in B. CountTriples sums this overlap over the shifts in A. The difference is in the naturals.

**Theorem 1.4 (Complementing preserves directional loss).**

$$\forall G: Type, \forall group: \operatorname{AddCommGroup}\left(G\right), \forall finite: \operatorname{Fintype}\left(G\right), \forall decEq: \operatorname{DecidableEq}\left(G\right), \forall B: \operatorname{Finset}\left(G\right), \forall d: G, (\operatorname{card}\left(\operatorname{Complement}\left(B\right)\right) - \operatorname{Overlap}\left(\operatorname{Complement}\left(B\right), d\right)) = (\operatorname{card}\left(B\right) - \operatorname{Overlap}\left(B, d\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.loss_compl_general` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complement is in the full finite group. The two losses agree by counting a subset and its translate.

**Theorem 1.5 (The unique partial fiber satisfies the twenty-shift bound).**

$$\forall A , S , C: \operatorname{Finset}\left(Cube \times F\right), \forall s , m , q , f , low: \mathbb{N}, (s , m , q , f , low) \in ProfileRows \land \operatorname{card}\left(A\right) = 20 \land \operatorname{card}\left(S\right) = s \land S \subseteq A \land 0 \in S \land (\forall d: Cube \times F, d \in S \implies \operatorname{snd}\left(d\right) = 0) \land \operatorname{card}\left(C\right) = m \land \operatorname{PartialPattern}\left(m, \operatorname{card}\left(\operatorname{Slice}\left(C, 0\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C, 1\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C, 2\right)\right)\right) \land (\forall d: Cube \times F, d \in S \implies (\operatorname{card}\left(C\right) - \operatorname{Overlap}\left(C, d\right)) \leq q) \land (\forall d: Cube \times F, d \in A \setminus S \implies q \leq (\operatorname{card}\left(C\right) - \operatorname{Overlap}\left(C, d\right))) \land low \leq (s \cdot \operatorname{card}\left(C\right) - \operatorname{CountTriples}\left(S, C\right)) \implies \operatorname{DeficitTwenty}\left(\operatorname{Residue}\left(m\right)\right) \leq (20 \cdot \operatorname{card}\left(C\right) - \operatorname{CountTriples}\left(A, C\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.close_partial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ternary field is F and Cube is its three-dimensional vector space. Slice(C,k) is the cube section at level k. The row supplies the permitted occupancy, directional cap, spread and lower budget. The proof uses the cardinality-square bound for sizes five and eight and directional matching bounds for the other sizes.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.close_partial`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.loss_compl_general`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.loss_eq_unique_partial_fiber`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.stays_in_unique_partial_fiber`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.sum_losses_eq`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate](JohnsonRaviTwentyCertificate.md)
