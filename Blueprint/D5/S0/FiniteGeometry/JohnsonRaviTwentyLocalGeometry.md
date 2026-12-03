# Directional loss in the unique partial fiber

## Abstract

Directional loss in the unique partial fiber

**Theorem 1.1 (The drop in fiber occupancy is bounded by directional loss).**

$$\forall P: Type, \forall W: Type, \forall groupP: \operatorname{AddCommGroup}\left(P\right), \forall finiteP: \operatorname{Fintype}\left(P\right), \forall decEqP: \operatorname{DecidableEq}\left(P\right), \forall groupW: \operatorname{AddCommGroup}\left(W\right), \forall decEqW: \operatorname{DecidableEq}\left(W\right), \forall B: \operatorname{Finset}\left(P \times W\right), \forall d: P \times W, \forall w: W, (\operatorname{card}\left(\operatorname{Fiber}\left(B, w\right)\right) - \operatorname{card}\left(\operatorname{Fiber}\left(B, \operatorname{snd}\left(d\right) + w\right)\right)) \leq (\operatorname{card}\left(B\right) - \operatorname{Overlap}\left(B, d\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.across_le_loss` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fiber(B,w) consists of the first coordinates of the points of B with second coordinate w. Loss is cardinality minus overlap under the shift, with subtraction in the naturals. Points of the starting fiber that survive the shift inject into the target fiber. Each remaining point contributes to the directional loss in B.

**Theorem 1.2 (Small loss forces the shift to preserve the fiber).**

$$\forall P: Type, \forall W: Type, \forall groupP: \operatorname{AddCommGroup}\left(P\right), \forall finiteP: \operatorname{Fintype}\left(P\right), \forall decEqP: \operatorname{DecidableEq}\left(P\right), \forall groupW: \operatorname{AddCommGroup}\left(W\right), \forall decEqW: \operatorname{DecidableEq}\left(W\right), \forall B: \operatorname{Finset}\left(P \times W\right), \forall w: W, \forall d: P \times W, \forall q: \mathbb{N}, (\forall v: W, v \neq w \implies \operatorname{Fiber}\left(B, v\right) = \emptyset \lor \operatorname{Fiber}\left(B, v\right) = Univ) \land (\operatorname{card}\left(B\right) - \operatorname{Overlap}\left(B, d\right)) \leq q \land q < \operatorname{card}\left(\operatorname{Fiber}\left(B, w\right)\right) \land q + \operatorname{card}\left(\operatorname{Fiber}\left(B, w\right)\right) < \operatorname{card}\left(P\right) \implies \operatorname{snd}\left(d\right) = 0$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.stays_in_unique_partial_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fiber(B,w) consists of the first coordinates of the points of B with second coordinate w. The empty set and Univ are the two extreme fibers. Loss is cardinality minus overlap under the shift. A shift to either extreme would lose more than q in one of the two directions.

**Theorem 1.3 (All loss is in the partial fiber).**

$$\forall P: Type, \forall W: Type, \forall groupP: \operatorname{AddCommGroup}\left(P\right), \forall finiteP: \operatorname{Fintype}\left(P\right), \forall decEqP: \operatorname{DecidableEq}\left(P\right), \forall groupW: \operatorname{AddCommGroup}\left(W\right), \forall decEqW: \operatorname{DecidableEq}\left(W\right), \forall finiteW: \operatorname{Fintype}\left(W\right), \forall B: \operatorname{Finset}\left(P \times W\right), \forall w: W, \forall d: P, (\forall v: W, v \neq w \implies \operatorname{Fiber}\left(B, v\right) = \emptyset \lor \operatorname{Fiber}\left(B, v\right) = Univ) \implies (\operatorname{card}\left(B\right) - \operatorname{Overlap}\left(B, (d , 0)\right)) = (\operatorname{card}\left(\operatorname{Fiber}\left(B, w\right)\right) - \operatorname{Overlap}\left(\operatorname{Fiber}\left(B, w\right), d\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.loss_eq_unique_partial_fiber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A shift (d,0) preserves every second coordinate. Empty and full fibers each contribute zero.

**Theorem 1.4 (Total directional loss is the triple-count deficit).**

$$\forall G: Type, \forall add: \operatorname{Add}\left(G\right), \forall decEq: \operatorname{DecidableEq}\left(G\right), \forall A , B: \operatorname{Finset}\left(G\right), \sum_{d \in A} ((\operatorname{card}\left(B\right) - \operatorname{Overlap}\left(B, d\right))) = (\operatorname{card}\left(A\right) \cdot \operatorname{card}\left(B\right) - \operatorname{CountTriples}\left(A, B\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.sum_losses_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Overlap counts points b of B with d+b in B. CountTriples sums this overlap over the shifts in A. The difference is in the naturals.

**Theorem 1.5 (Complementing preserves directional loss).**

$$\forall G: Type, \forall group: \operatorname{AddCommGroup}\left(G\right), \forall finite: \operatorname{Fintype}\left(G\right), \forall decEq: \operatorname{DecidableEq}\left(G\right), \forall B: \operatorname{Finset}\left(G\right), \forall d: G, (\operatorname{card}\left(\operatorname{Complement}\left(B\right)\right) - \operatorname{Overlap}\left(\operatorname{Complement}\left(B\right), d\right)) = (\operatorname{card}\left(B\right) - \operatorname{Overlap}\left(B, d\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.loss_compl_general` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The complement is in the full finite group. The two losses agree by counting a subset and its translate.

**Theorem 1.6 (The unique partial fiber satisfies the twenty-shift bound).**

$$\forall A , S , C: \operatorname{Finset}\left(Cube \times F\right), \forall s , m , q , f , low: \mathbb{N}, (s , m , q , f , low) \in ProfileRows \land \operatorname{card}\left(A\right) = 20 \land \operatorname{card}\left(S\right) = s \land S \subseteq A \land 0 \in S \land (\forall d: Cube \times F, d \in S \implies \operatorname{snd}\left(d\right) = 0) \land \operatorname{card}\left(C\right) = m \land \operatorname{PartialPattern}\left(m, \operatorname{card}\left(\operatorname{Slice}\left(C, 0\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C, 1\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C, 2\right)\right)\right) \land (\forall d: Cube \times F, d \in S \implies (\operatorname{card}\left(C\right) - \operatorname{Overlap}\left(C, d\right)) \leq q) \land (\forall d: Cube \times F, d \in A \setminus S \implies q \leq (\operatorname{card}\left(C\right) - \operatorname{Overlap}\left(C, d\right))) \land low \leq (s \cdot \operatorname{card}\left(C\right) - \operatorname{CountTriples}\left(S, C\right)) \implies \operatorname{DeficitTwenty}\left(\operatorname{Residue}\left(m\right)\right) \leq (20 \cdot \operatorname{card}\left(C\right) - \operatorname{CountTriples}\left(A, C\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.close_partial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ternary field is F and Cube is its three-dimensional vector space. Slice(C,k) is the cube section at level k. The row supplies the permitted occupancy, directional cap, spread and lower budget. The proof uses the cardinality-square bound for sizes five and eight and directional matching bounds for the other sizes.

**Definition 1.7 (Cube translation).**

$$\forall u: Cube, \forall X: \operatorname{Finset}\left(Cube\right), \operatorname{Translate}\left(u, X\right) = \{x \in Cube \mid (x - u) \in X\}$$

*Formalization.* `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.translate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The image of X under addition of u.

**Theorem 1.8 (Membership in a translated set).**

$$\forall u , x: Cube, \forall X: \operatorname{Finset}\left(Cube\right), x \in \operatorname{Translate}\left(u, X\right) \iff (x - u) \in X$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.mem_translate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Translation by u is a bijection with inverse translation by minus u.

**Theorem 1.9 (Composing translations).**

$$\forall u , v: Cube, \forall X: \operatorname{Finset}\left(Cube\right), \operatorname{Translate}\left(u + v, X\right) = \operatorname{Translate}\left(u, \operatorname{Translate}\left(v, X\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.translate_add` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Composition adds the two translation vectors.

**Definition 1.10 (Overlap between successive slices).**

$$\forall C: \operatorname{Finset}\left(Cube \times F\right), \forall u: Cube, \forall z: F, \operatorname{Cross}\left(C, u, z\right) = \operatorname{card}\left(\{x \in \operatorname{Slice}\left(C, z\right) \mid u + x \in \operatorname{Slice}\left(C, 1 + z\right)\}\right)$$

*Formalization.* `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.cross` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Count points in slice z whose translate lies in slice 1+z.

**Theorem 1.11 (Cross overlap bound).**

$$\forall C: \operatorname{Finset}\left(Cube \times F\right), \forall u: Cube, \forall z: F, \operatorname{Cross}\left(C, u, z\right) \leq \operatorname{min}\left(\operatorname{card}\left(\operatorname{Slice}\left(C, z\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C, 1 + z\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.cross_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A matched point belongs to both slices after translation.

**Theorem 1.12 (Transverse overlap decomposition).**

$$\forall C: \operatorname{Finset}\left(Cube \times F\right), \forall u: Cube, \operatorname{Overlap}\left(C, (u , 1)\right) = \sum_{z \in F} (\operatorname{Cross}\left(C, u, z\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.cross_eq_sum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every point has one second coordinate.

**Theorem 1.13 (Saturated cross forces a translate).**

$$\forall C: \operatorname{Finset}\left(Cube \times F\right), \forall u: Cube, \forall z: F, \operatorname{card}\left(\operatorname{Slice}\left(C, z\right)\right) = \operatorname{card}\left(\operatorname{Slice}\left(C, 1 + z\right)\right) \land \sum_{w \in F} (\operatorname{min}\left(\operatorname{card}\left(\operatorname{Slice}\left(C, w\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C, 1 + w\right)\right)\right)) \leq \operatorname{Overlap}\left(C, (u , 1)\right) \implies \operatorname{Translate}\left(u, \operatorname{Slice}\left(C, z\right)\right) = \operatorname{Slice}\left(C, 1 + z\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.full_cross_forces_translation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Equal slice sizes and saturation force equality after translation.

**Theorem 1.14 (Divisibility of saturated alignment count).**

$$\forall C: \operatorname{Finset}\left(Cube \times F\right), \forall z: F, \operatorname{Nonempty}\left(\operatorname{Slice}\left(C, z\right)\right) \land \operatorname{card}\left(\operatorname{Slice}\left(C, z\right)\right) = \operatorname{card}\left(\operatorname{Slice}\left(C, 1 + z\right)\right) \implies \exists k: \mathbb{N}, \operatorname{card}\left(\{u \in Cube \mid \sum_{w \in F} (\operatorname{min}\left(\operatorname{card}\left(\operatorname{Slice}\left(C, w\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C, 1 + w\right)\right)\right)) \leq \operatorname{Overlap}\left(C, (u , 1)\right)\}\right) \leq k \land (k = 0 \lor (\operatorname{Divides}\left(k, 27\right) \land k \leq \operatorname{card}\left(\operatorname{Slice}\left(C, z\right)\right)))$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.saturated_transverse_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number of matching translations is bounded by the order of the stabilizer of the nonempty slice.

**Theorem 1.15 (Bound on shifts with high overlap).**

$$\forall C: \operatorname{Finset}\left(Cube \times F\right), \forall k , h , t: \mathbb{N}, (\operatorname{card}\left(\operatorname{Slice}\left(C, 0\right)\right)^{2} + \operatorname{card}\left(\operatorname{Slice}\left(C, 1\right)\right)^{2} + \operatorname{card}\left(\operatorname{Slice}\left(C, 2\right)\right)^{2} - \operatorname{card}\left(C\right)) < k \cdot (h + 1) \land \operatorname{card}\left(\{u \in Cube \mid k \leq \operatorname{Overlap}\left(C, (u , 1)\right)\}\right) \leq t \implies \operatorname{card}\left(\{d \in (Cube \times F) \mid d \neq 0 \land k \leq \operatorname{Overlap}\left(C, d\right)\}\right) \leq h + 2 \cdot t$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.count_high_overlap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The horizontal mass bounds the horizontal count. The two other signs contribute equally.

**Theorem 1.16 (Score bound at an overlap threshold).**

$$\forall C , R: \operatorname{Finset}\left(Cube \times F\right), \forall k: \mathbb{N}, 0 < k \land (\forall d: Cube \times F, d \in R \implies \operatorname{Overlap}\left(C, d\right) \leq k) \implies \sum_{d \in R} (\operatorname{Overlap}\left(C, d\right)) \leq (k - 1) \cdot \operatorname{card}\left(R\right) + \operatorname{card}\left(\{d \in R \mid k \leq \operatorname{Overlap}\left(C, d\right)\}\right)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.score_bound_at_threshold` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every overlap below k is at most k-1.

**Theorem 1.17 (Tail score bound).**

$$\forall S , A , C: \operatorname{Finset}\left(Cube \times F\right), \forall k , m , t: \mathbb{N}, 0 < k \land S \subseteq A \land (\forall d: Cube \times F, d \in S \implies \operatorname{snd}\left(d\right) = 0) \land \operatorname{card}\left(\operatorname{Slice}\left(C, 0\right)\right)^{2} + \operatorname{card}\left(\operatorname{Slice}\left(C, 1\right)\right)^{2} + \operatorname{card}\left(\operatorname{Slice}\left(C, 2\right)\right)^{2} \leq \operatorname{CountTriples}\left(S, C\right) + m \land \operatorname{card}\left(\{u \in Cube \mid k \leq \operatorname{Overlap}\left(C, (u , 1)\right)\}\right) \leq t \land (\forall d: Cube \times F, d \in (A \setminus S) \implies \operatorname{Overlap}\left(C, d\right) \leq k) \implies \operatorname{CountTriples}\left(A, C\right) \leq \operatorname{CountTriples}\left(S, C\right) + m + (k - 1) \cdot \operatorname{card}\left((A \setminus S)\right) + 2 \cdot t$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.tail_score_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Separate the horizontal mass and the two signs of transverse high overlap.

**Theorem 1.18 (Geometry of the twenty-shift partial patterns).**

$$\forall C: \operatorname{Finset}\left(Cube \times F\right), \forall m: \mathbb{N}, \operatorname{card}\left(C\right) = m \land \operatorname{PartialPattern}\left(m, \operatorname{card}\left(\operatorname{Slice}\left(C, 0\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C, 1\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C, 2\right)\right)\right) \land m \neq 5 \land m \neq 8 \implies \exists z: F, \operatorname{card}\left(\operatorname{Slice}\left(C, z\right)\right) = \operatorname{card}\left(\operatorname{Slice}\left(C, 1 + z\right)\right) \land 0 < \operatorname{card}\left(\operatorname{Slice}\left(C, z\right)\right) \land ((m = 12 \land \operatorname{card}\left(\operatorname{Slice}\left(C, z\right)\right) \leq 6 \land \sum_{w \in F} (\operatorname{min}\left(\operatorname{card}\left(\operatorname{Slice}\left(C, w\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C, 1 + w\right)\right)\right)) = 6 \land \operatorname{card}\left(\operatorname{Slice}\left(C, 0\right)\right)^{2} + \operatorname{card}\left(\operatorname{Slice}\left(C, 1\right)\right)^{2} + \operatorname{card}\left(\operatorname{Slice}\left(C, 2\right)\right)^{2} = 72) \lor (m = 11 \land \operatorname{card}\left(\operatorname{Slice}\left(C, z\right)\right) \leq 2 \land \sum_{w \in F} (\operatorname{min}\left(\operatorname{card}\left(\operatorname{Slice}\left(C, w\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C, 1 + w\right)\right)\right)) = 3 \land \operatorname{card}\left(\operatorname{Slice}\left(C, 0\right)\right)^{2} + \operatorname{card}\left(\operatorname{Slice}\left(C, 1\right)\right)^{2} + \operatorname{card}\left(\operatorname{Slice}\left(C, 2\right)\right)^{2} = 83) \lor (m = 13 \land \operatorname{card}\left(\operatorname{Slice}\left(C, z\right)\right) \leq 2 \land \sum_{w \in F} (\operatorname{min}\left(\operatorname{card}\left(\operatorname{Slice}\left(C, w\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C, 1 + w\right)\right)\right)) = 6 \land \operatorname{card}\left(\operatorname{Slice}\left(C, 0\right)\right)^{2} + \operatorname{card}\left(\operatorname{Slice}\left(C, 1\right)\right)^{2} + \operatorname{card}\left(\operatorname{Slice}\left(C, 2\right)\right)^{2} = 89))$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.shape_geometry` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three occupancies determine the horizontal mass and the sum of adjacent minima.

**Theorem 1.19 (Horizontal score bound).**

$$\forall S , C: \operatorname{Finset}\left(Cube \times F\right), (\forall d: Cube \times F, d \in S \implies \operatorname{snd}\left(d\right) = 0) \implies \operatorname{CountTriples}\left(S, C\right) \leq \operatorname{card}\left(\operatorname{Slice}\left(C, 0\right)\right)^{2} + \operatorname{card}\left(\operatorname{Slice}\left(C, 1\right)\right)^{2} + \operatorname{card}\left(\operatorname{Slice}\left(C, 2\right)\right)^{2}$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.horizontal_score_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Only pairs in the same slice contribute to horizontal shifts.

**Theorem 1.20 (Saturation of the nonzero prefix losses).**

$$\forall S , C: \operatorname{Finset}\left(Cube \times F\right), \forall q: \mathbb{N}, 0 \in S \land (\forall d: Cube \times F, d \in S \implies (\operatorname{card}\left(C\right) - \operatorname{Overlap}\left(C, d\right)) \leq q) \land (\operatorname{card}\left(S\right) - 1) \cdot q \leq (\operatorname{card}\left(S\right) \cdot \operatorname{card}\left(C\right) - \operatorname{CountTriples}\left(S, C\right)) \implies \forall d: Cube \times F, d \in S \land d \neq 0 \implies q \leq (\operatorname{card}\left(C\right) - \operatorname{Overlap}\left(C, d\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.saturated_prefix` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The zero shift contributes zero loss. The total budget forces the other losses to attain the cap.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.across_le_loss`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.close_partial`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.count_high_overlap`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.cross`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.cross_eq_sum`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.cross_le`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.full_cross_forces_translation`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.horizontal_score_le`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.loss_compl_general`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.loss_eq_unique_partial_fiber`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.mem_translate`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.saturated_prefix`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.saturated_transverse_count`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.score_bound_at_threshold`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.shape_geometry`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.stays_in_unique_partial_fiber`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.sum_losses_eq`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.tail_score_le`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.translate`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry.translate_add`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyCertificate](JohnsonRaviTwentyCertificate.md)
