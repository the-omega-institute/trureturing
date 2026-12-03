# Transport through four-dimensional fibers

## Abstract

Transport through four-dimensional fibers

**Theorem 1.1 (Transverse coordinates with the full shift map).**

$$\begin{aligned}\forall n: \mathbb{N}, \forall S , B: \operatorname{Finset}\left(\operatorname{Ambient}\left(n\right)\right), \forall u , v , w , z: \operatorname{Ambient}\left(n\right), (\forall p: \operatorname{Ambient}\left(n\right), p \in S \implies -p \in S) \land 0 \in S \land u \in S \land v \in S \land w \in S \land \operatorname{LinearIndependent}\left(F, [u , v , w]\right) \land (\forall p: \operatorname{Ambient}\left(n\right), p \in S \implies p \in \operatorname{Span}\left(F, [u , v , w]\right)) \land \neg (z \in \operatorname{Span}\left(F, [u , v , w]\right)) \land (\forall p: \operatorname{Ambient}\left(n\right), p \in S \implies \operatorname{Overlap}\left(B, z\right) \leq \operatorname{Overlap}\left(B, p\right)) \land \operatorname{K}\left(n, S, B, z\right) \implies False\\\forall n: \mathbb{N}, \forall S , B: \operatorname{Finset}\left(\operatorname{Ambient}\left(n\right)\right), \forall z: \operatorname{Ambient}\left(n\right), \operatorname{K}\left(n, S, B, z\right) \iff \forall W: \operatorname{Submodule}\left(F, \operatorname{Ambient}\left(n\right)\right), \forall finiteW: \operatorname{Fintype}\left(W\right), \forall e: \operatorname{AddIso}\left(\operatorname{Ambient}\left(n\right), (Cube \times F) \times W\right), \forall D: \operatorname{Finset}\left(Cube\right), \operatorname{MapLift}\left(\operatorname{Horizontal}\left(D\right), e\right) = S \land \operatorname{card}\left(D\right) = \operatorname{card}\left(S\right) \land 0 \in D \land (\forall p: Cube, p \in D \implies -p \in D) \land First \in D \land Second \in D \land Third \in D \land (\forall i: W, \forall p: Cube, p \in D \implies (\operatorname{card}\left(\operatorname{Fiber}\left(e, B, i\right)\right) - \operatorname{Overlap}\left(\operatorname{Fiber}\left(e, B, i\right), (p , 0)\right)) \leq (\operatorname{card}\left(B\right) - \operatorname{Overlap}\left(B, z\right))) \land \sum_{i: W} (\operatorname{Residue}\left(\operatorname{card}\left(\operatorname{Slice}\left(\operatorname{Fiber}\left(e, B, i\right), 0\right)\right) + \operatorname{card}\left(\operatorname{Slice}\left(\operatorname{Fiber}\left(e, B, i\right), 1\right)\right) + \operatorname{card}\left(\operatorname{Slice}\left(\operatorname{Fiber}\left(e, B, i\right), 2\right)\right)\right)) = \operatorname{Residue}\left(\operatorname{card}\left(B\right)\right) \land \sum_{i: W} (\operatorname{Spread}\left(\operatorname{card}\left(\operatorname{Slice}\left(\operatorname{Fiber}\left(e, B, i\right), 0\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(\operatorname{Fiber}\left(e, B, i\right), 1\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(\operatorname{Fiber}\left(e, B, i\right), 2\right)\right)\right)) \leq (\operatorname{card}\left(B\right) - \operatorname{Overlap}\left(B, z\right)) \land \sum_{i: W} ((\operatorname{card}\left(S\right) \cdot \operatorname{card}\left(\operatorname{Fiber}\left(e, B, i\right)\right) - \operatorname{CountTriples}\left(\operatorname{Horizontal}\left(D\right), \operatorname{Fiber}\left(e, B, i\right)\right))) = (\operatorname{card}\left(S\right) \cdot \operatorname{card}\left(B\right) - \operatorname{CountTriples}\left(S, B\right)) \implies False\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyFiberReduction.with_full_transverse_coordinates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Ambient(n) is the n-dimensional ternary vector space. The ground field F has three elements and Cube is its third power. Horizontal(D) is the set of shifts (p,0) for p in D. Lift(e,p) sends p to the inverse image of (p,0), and Fiber(e,B,i) takes the section of e(B) at i. First, Second and Third are the three standard cube directions. The continuation K is stated for every finite index subspace and every candidate coordinate map satisfying the displayed constraints. The construction supplies one such map.

**Theorem 1.2 (The occupancy constraints leave one partial fiber).**

$$\forall W: Type, \forall finiteW: \operatorname{Fintype}\left(W\right), \forall C: W \to \operatorname{Finset}\left(Cube \times F\right), \forall a , b , c: W \to \operatorname{Fin}\left(28\right), \forall s , m , q , f , low: \mathbb{N}, (s , m , q , f , low) \in ProfileRows \land (\forall i: W, \operatorname{val}\left(a\left(i\right)\right) = \operatorname{card}\left(\operatorname{Slice}\left(C\left(i\right), 0\right)\right)) \land (\forall i: W, \operatorname{val}\left(b\left(i\right)\right) = \operatorname{card}\left(\operatorname{Slice}\left(C\left(i\right), 1\right)\right)) \land (\forall i: W, \operatorname{val}\left(c\left(i\right)\right) = \operatorname{card}\left(\operatorname{Slice}\left(C\left(i\right), 2\right)\right)) \land \sum_{i: W} (\operatorname{Spread}\left(\operatorname{val}\left(a\left(i\right)\right), \operatorname{val}\left(b\left(i\right)\right), \operatorname{val}\left(c\left(i\right)\right)\right)) = f \land (\forall i: W, \operatorname{AllowedOccupancy}\left(s, \operatorname{Residue}\left(m\right), f, a\left(i\right), b\left(i\right), c\left(i\right)\right) = true) \implies \exists w: W, \operatorname{card}\left(C\left(w\right)\right) = m \land \operatorname{PartialPattern}\left(m, \operatorname{card}\left(\operatorname{Slice}\left(C\left(w\right), 0\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C\left(w\right), 1\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C\left(w\right), 2\right)\right)\right) \land (\forall i: W, i \neq w \implies C\left(i\right) = \emptyset \lor C\left(i\right) = Univ)$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyFiberReduction.unique_partial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The three functions record the cardinalities of the sections at levels zero, one and two. The partial fiber contributes all positive spread; each other fiber is empty or is the full four-dimensional space.

**Theorem 1.3 (The local bound closes the ambient partial-fiber case).**

$$\forall n: \mathbb{N}, \forall A , S , B: \operatorname{Finset}\left(\operatorname{Ambient}\left(n\right)\right), \forall z: \operatorname{Ambient}\left(n\right), \forall W: \operatorname{Submodule}\left(F, \operatorname{Ambient}\left(n\right)\right), \forall finiteW: \operatorname{Fintype}\left(W\right), \forall e: \operatorname{AddIso}\left(\operatorname{Ambient}\left(n\right), (Cube \times F) \times W\right), \forall D: \operatorname{Finset}\left(Cube\right), \forall C: W \to \operatorname{Finset}\left(Cube \times F\right), \forall w: W, \forall s , m , q , f , low: \mathbb{N}, (s , m , q , f , low) \in ProfileRows \land \operatorname{card}\left(A\right) = 20 \land \operatorname{card}\left(S\right) = s \land S \subseteq A \land 0 \in S \land \operatorname{MapLift}\left(\operatorname{Horizontal}\left(D\right), e\right) = S \land (\forall i: W, C\left(i\right) = \operatorname{Fiber}\left(e, B, i\right)) \land \operatorname{card}\left(C\left(w\right)\right) = m \land \operatorname{PartialPattern}\left(m, \operatorname{card}\left(\operatorname{Slice}\left(C\left(w\right), 0\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C\left(w\right), 1\right)\right), \operatorname{card}\left(\operatorname{Slice}\left(C\left(w\right), 2\right)\right)\right) \land (\forall i: W, i \neq w \implies C\left(i\right) = \emptyset \lor C\left(i\right) = Univ) \land q = (\operatorname{card}\left(B\right) - \operatorname{Overlap}\left(B, z\right)) \land (\forall p: \operatorname{Ambient}\left(n\right), p \in A \implies (\operatorname{card}\left(B\right) - \operatorname{Overlap}\left(B, p\right)) + 1 \leq \operatorname{min}\left(m, 9\right)) \land (\forall p: \operatorname{Ambient}\left(n\right), p \in S \implies \operatorname{Overlap}\left(B, z\right) \leq \operatorname{Overlap}\left(B, p\right)) \land (\forall p: \operatorname{Ambient}\left(n\right), \neg (p \in S) \implies \operatorname{Overlap}\left(B, p\right) \leq \operatorname{Overlap}\left(B, z\right)) \land low \leq (s \cdot \operatorname{card}\left(B\right) - \operatorname{CountTriples}\left(S, B\right)) \implies \operatorname{DeficitTwenty}\left(\operatorname{Residue}\left(m\right)\right) \leq (20 \cdot \operatorname{card}\left(B\right) - \operatorname{CountTriples}\left(A, B\right))$$

*Proof.* Machine-checked in Lean as `D5/S0/FiniteGeometry/JohnsonRaviTwentyFiberReduction.close_ambient_partial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every shift in A has loss below both gaps between the partial fiber and an extreme fiber. Consequently these shifts preserve the transverse index. The local loss identity and injectivity carry the capped prefix and the total deficit to the partial fiber, where the bound applies.

## References

- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFiberReduction.close_ambient_partial`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFiberReduction.unique_partial`
- Truth anchor: `D5/S0/FiniteGeometry/JohnsonRaviTwentyFiberReduction.with_full_transverse_coordinates`
- Dependency: [D5/S0/FiniteGeometry/JohnsonRaviTwentyLocalGeometry](JohnsonRaviTwentyLocalGeometry.md)
