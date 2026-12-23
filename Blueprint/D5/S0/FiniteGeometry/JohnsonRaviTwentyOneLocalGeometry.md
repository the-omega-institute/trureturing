# Directional loss in the unique partial fiber

## Abstract

Directional loss in the unique partial fiber

**Theorem 1.1 (Local bound at eight, ten and thirteen points).**

$$\forall A , S , C: \operatorname{Finset}\left(Cube \times F\right), \forall s , m , q , f , low: \mathbb{N}, (s , m , q , f , low) \in ProfileRows \land \operatorname{card}\left(A\right) = 21 \land \operatorname{card}\left(S\right) = s \land S \subseteq A \land (\forall d: Cube \times F, d \in S \implies \operatorname{snd}\left(d\right) = 0) \land \operatorname{PartialPattern}\left(s, m, \operatorname{card}\left(\operatorname{Slice}\left(C, 0\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C, 1\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C, 2\right)\right)\right) \land (\forall d: Cube \times F, d \in A \setminus S \implies q \leq (\operatorname{card}\left(C\right) - \operatorname{Overlap}\left(C, d\right))) \land (m = 8 \lor m = 10 \lor (m = 13 \land \operatorname{card}\left(C\right) = 13)) \implies \operatorname{DeficitTwentyOne}\left(\operatorname{Residue}\left(m\right)\right) \leq (21 \cdot \operatorname{card}\left(C\right) - \operatorname{CountTriples}\left(A, C\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneLocalGeometry.close_eight_ten_thirteen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The cardinality square bound and the slice matching bounds give the local deficit.

**Theorem 1.2 (Exclusion at residue eleven).**

$$\forall A , S , C: \operatorname{Finset}\left(Cube \times F\right), \forall s , m , q , f , low: \mathbb{N}, (s , m , q , f , low) \in ProfileRows \land \operatorname{card}\left(A\right) = 21 \land \operatorname{card}\left(S\right) = s \land S \subseteq A \land (\forall d: Cube \times F, d \in S \implies \operatorname{snd}\left(d\right) = 0) \land \operatorname{PartialPattern}\left(s, m, \operatorname{card}\left(\operatorname{Slice}\left(C, 0\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C, 1\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C, 2\right)\right)\right) \land (\forall d: Cube \times F, d \in A \setminus S \implies q \leq (\operatorname{card}\left(C\right) - \operatorname{Overlap}\left(C, d\right))) \land 0 \in S \land (\forall d: Cube \times F, d \in S \implies (\operatorname{card}\left(C\right) - \operatorname{Overlap}\left(C, d\right)) \leq q) \land (\forall d: Cube \times F, d \in A \implies (\operatorname{card}\left(C\right) - \operatorname{Overlap}\left(C, d\right)) \leq 7) \land low \leq (\operatorname{card}\left(S\right) \cdot \operatorname{card}\left(C\right) - \operatorname{CountTriples}\left(S, C\right)) \land (\operatorname{card}\left(S\right) \cdot \operatorname{card}\left(C\right) - \operatorname{CountTriples}\left(S, C\right)) + (21 - s) \cdot q + 2 \leq \operatorname{DeficitTwentyOne}\left(\operatorname{Residue}\left(m\right)\right) \land (21 \cdot \operatorname{card}\left(C\right) - \operatorname{CountTriples}\left(A, C\right)) + 2 \leq \operatorname{DeficitTwentyOne}\left(\operatorname{Residue}\left(m\right)\right) \land m = 11 \implies False$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneLocalGeometry.close_remaining_eleven` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At most sixteen nonzero shifts can attain overlap five.

**Theorem 1.3 (Exclusion at residue twelve).**

$$\forall A , S , C: \operatorname{Finset}\left(Cube \times F\right), \forall s , m , q , f , low: \mathbb{N}, (s , m , q , f , low) \in ProfileRows \land \operatorname{card}\left(A\right) = 21 \land \operatorname{card}\left(S\right) = s \land S \subseteq A \land (\forall d: Cube \times F, d \in S \implies \operatorname{snd}\left(d\right) = 0) \land \operatorname{PartialPattern}\left(s, m, \operatorname{card}\left(\operatorname{Slice}\left(C, 0\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C, 1\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C, 2\right)\right)\right) \land (\forall d: Cube \times F, d \in A \setminus S \implies q \leq (\operatorname{card}\left(C\right) - \operatorname{Overlap}\left(C, d\right))) \land 0 \in S \land (\forall d: Cube \times F, d \in S \implies (\operatorname{card}\left(C\right) - \operatorname{Overlap}\left(C, d\right)) \leq q) \land (\forall d: Cube \times F, d \in A \implies (\operatorname{card}\left(C\right) - \operatorname{Overlap}\left(C, d\right)) \leq 7) \land low \leq (\operatorname{card}\left(S\right) \cdot \operatorname{card}\left(C\right) - \operatorname{CountTriples}\left(S, C\right)) \land (\operatorname{card}\left(S\right) \cdot \operatorname{card}\left(C\right) - \operatorname{CountTriples}\left(S, C\right)) + (21 - s) \cdot q + 2 \leq \operatorname{DeficitTwentyOne}\left(\operatorname{Residue}\left(m\right)\right) \land (21 \cdot \operatorname{card}\left(C\right) - \operatorname{CountTriples}\left(A, C\right)) + 2 \leq \operatorname{DeficitTwentyOne}\left(\operatorname{Residue}\left(m\right)\right) \land m = 12 \implies False$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneLocalGeometry.close_remaining_twelve` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Saturated alignments force a common period of order three if the score exceeds the bound.

**Theorem 1.4 (Exclusion at complement occupancy sixty-seven).**

$$\forall A , S , C: \operatorname{Finset}\left(Cube \times F\right), \forall s , m , q , f , low: \mathbb{N}, (s , m , q , f , low) \in ProfileRows \land \operatorname{card}\left(A\right) = 21 \land \operatorname{card}\left(S\right) = s \land S \subseteq A \land (\forall d: Cube \times F, d \in S \implies \operatorname{snd}\left(d\right) = 0) \land \operatorname{PartialPattern}\left(s, m, \operatorname{card}\left(\operatorname{Slice}\left(C, 0\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C, 1\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C, 2\right)\right)\right) \land (\forall d: Cube \times F, d \in A \setminus S \implies q \leq (\operatorname{card}\left(C\right) - \operatorname{Overlap}\left(C, d\right))) \land 0 \in S \land (\forall d: Cube \times F, d \in S \implies (\operatorname{card}\left(C\right) - \operatorname{Overlap}\left(C, d\right)) \leq q) \land (\forall d: Cube \times F, d \in A \implies (\operatorname{card}\left(C\right) - \operatorname{Overlap}\left(C, d\right)) \leq 7) \land low \leq (\operatorname{card}\left(S\right) \cdot \operatorname{card}\left(C\right) - \operatorname{CountTriples}\left(S, C\right)) \land (\operatorname{card}\left(S\right) \cdot \operatorname{card}\left(C\right) - \operatorname{CountTriples}\left(S, C\right)) + (21 - s) \cdot q + 2 \leq \operatorname{DeficitTwentyOne}\left(\operatorname{Residue}\left(m\right)\right) \land (21 \cdot \operatorname{card}\left(C\right) - \operatorname{CountTriples}\left(A, C\right)) + 2 \leq \operatorname{DeficitTwentyOne}\left(\operatorname{Residue}\left(m\right)\right) \land (m = 13 \land \operatorname{card}\left(C\right) = 67) \implies False$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneLocalGeometry.close_remaining_thirteen_complement` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Complementation reduces the fiber to fourteen points in two seven-point slices.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneLocalGeometry.close_eight_ten_thirteen`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneLocalGeometry.close_remaining_eleven`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneLocalGeometry.close_remaining_thirteen_complement`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyOneLocalGeometry.close_remaining_twelve`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyOneCertificate](JohnsonRaviTwentyOneCertificate.md)
