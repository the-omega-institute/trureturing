# Zigzag Holonomy Coboundary Criterion

## Abstract

A function on the vertices of a quiver is a potential for group gains exactly when the weight of every zigzag path telescopes against it. A potential exists exactly when every closed zigzag has holonomy one, and one base point in each weakly connected component suffices; the potentials then form a single free orbit under left multiplication by functions on the weakly connected components.

**Definition 1.1 (Signed gains on the symmetrized quiver).**

$$\begin{gathered}\forall V: \operatorname{Type}, [\operatorname{Quiver}\left(V\right)], \forall G: \operatorname{Type}, [\operatorname{Group}\left(G\right)],\\{}\forall gain: \forall a, b: V, (a \longrightarrow b) \to G,\\{}\forall a, b: V, \forall e: a \longrightarrow b,\\{}\operatorname{signedGain}(gain)(\operatorname{inl}(e)) = gain(e) \land \operatorname{signedGain}(gain)(\operatorname{inr}(e)) = gain(e)^{-1}.\end{gathered}$$

*Formalization.* `D5/S3/ConceptDynamics/Gluing/ZigzagHolonomyCoboundaryCriterion.signedGain` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An arrow of Symmetrify(V) from a to b is either inl(e) for an arrow e from a to b of V or inr(e) for an arrow e from b to a of V. The signed gain of a forward arrow is its gain and the signed gain of a reversed arrow is the inverse gain, so reversing an arrow of Symmetrify(V) inverts its signed gain.

**Theorem 1.2 (Potentials are the functions against which zigzag weights telescope).**

$$\begin{gathered}\forall V: \operatorname{Type}, [\operatorname{Quiver}\left(V\right)], \forall G: \operatorname{Type}, [\operatorname{Group}\left(G\right)],\\{}\forall gain: \forall a, b: V, (a \longrightarrow b) \to G,\\{}\forall f: V \to G, (\forall a, b: V, \forall e: a \longrightarrow b, gain(e) = f(a)^{-1} f(b)) \iff\\{}(\forall a, b: V, \forall p: \operatorname{Path}_{\operatorname{Symmetrify}(V)}(a, b), \operatorname{weight}(\operatorname{signedGain}(gain), p) = f(a)^{-1} f(b)).\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Gluing/ZigzagHolonomyCoboundaryCriterion.potential_iff_forall_weight_eq_inv_mul` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A path of Symmetrify(V) is a zigzag path of V. Its weight is the ordered product of the signed gains of its arrows, first arrow leftmost, and the empty path has weight one. The path need not be closed.

If f is a potential, induction on the path gives the right side: the empty path at a has weight f(a)^{-1} f(a) = 1. Appending a forward arrow e from b to c multiplies f(a)^{-1} f(b) by gain(e) = f(b)^{-1} f(c), and appending a reversed arrow e from c to b multiplies it by gain(e)^{-1} = f(c)^{-1} f(b); in both cases the product is f(a)^{-1} f(c).

Conversely, the path consisting of the single forward arrow inl(e) for an arrow e from a to b has weight gain(e), so the right side applied to that path is the coboundary equation for e.

**Theorem 1.3 (Coboundary gains are exactly the gains with trivial zigzag holonomy).**

$$\begin{gathered}\forall V: \operatorname{Type}, [\operatorname{Quiver}\left(V\right)], \forall G: \operatorname{Type}, [\operatorname{Group}\left(G\right)],\\{}\forall gain: \forall a, b: V, (a \longrightarrow b) \to G,\\{}(\exists f: V \to G, \forall a, b: V, \forall e: a \longrightarrow b, gain(e) = f(a)^{-1} f(b)) \iff\\{}(\forall a: V, \forall p: \operatorname{Path}_{\operatorname{Symmetrify}(V)}(a, a), \operatorname{weight}(\operatorname{signedGain}(gain), p) = 1).\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Gluing/ZigzagHolonomyCoboundaryCriterion.exists_potential_iff_closed_zigzag_holonomy_eq_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Thomas Zaslavsky (1989). *Biased graphs. I. Bias, balance, and gains*. DOI: [10.1016/0095-8956(89)90063-4](https://doi.org/10.1016/0095-8956(89)90063-4).

*Commentary.*

V is a type of any universe whose arrow types lie in one fixed universe of types, and G is any group. A path of Symmetrify(V) is a zigzag path of V. Its weight is the ordered product of the signed gains of its arrows, first arrow leftmost, and the empty path has weight one.

If f is a vertex potential, the weight of every zigzag path from a to b telescopes to f(a)^{-1} f(b), so every closed zigzag has weight one. Conversely, fix a representative of every weakly connected component and, for each vertex v, a zigzag path from the representative of its component to v; let f(v) be the weight of that path. The endpoints of an arrow e from a to b lie in one component. The path to a, followed by e and by the reversed path to b, is closed at their common representative. Reversal inverts weights, so this closed zigzag has weight f(a) gain(e) f(b)^{-1}, and its triviality gives gain(e) = f(a)^{-1} f(b).

No connectivity, finiteness or commutativity is assumed, and loops, parallel arrows and antiparallel arrows are allowed. The hypothesis ranges over all closed zigzag paths, including paths that repeat vertices or arrows; a restriction to simple cycles is not asserted. Directed cycles do not suffice: two parallel arrows from a to b with gains g and 1 contain no directed cycle, yet the closed zigzag along the first arrow and back along the second has weight g, so no potential exists when g differs from 1.

For a relation adj on V with transition values t(u, v), the quiver whose arrows from u to v are the proofs of adj(u, v), with gain t(u, v), turns the left side into the existence of f with t(u, v) = f(u)^{-1} f(v) whenever adj(u, v). This is the coboundary convention of `D5/S3/ConceptDynamics/Gluing/GlobalFrameCoboundaryCriterion`.

For gain graphs, balance is classically defined through cycles: a gain graph is balanced when the gain around every cycle is the identity, and it is balanced exactly when switching by a vertex function makes every gain the identity. The statement here quantifies over all closed zigzag paths of a quiver rather than over cycles, so it does not by itself yield the classical criterion stated for cycles.

**Theorem 1.4 (One base point per component suffices).**

$$\begin{gathered}\forall V: \operatorname{Type}, [\operatorname{Quiver}\left(V\right)], \forall G: \operatorname{Type}, [\operatorname{Group}\left(G\right)],\\{}\forall gain: \forall a, b: V, (a \longrightarrow b) \to G,\\{}(\exists f: V \to G, \forall a, b: V, \forall e: a \longrightarrow b, gain(e) = f(a)^{-1} f(b)) \iff\\{}(\forall K: \operatorname{WeaklyConnectedComponent}(V), \exists r: V, \operatorname{mk}(r) = K \land\\{}\forall p: \operatorname{Path}_{\operatorname{Symmetrify}(V)}(r, r), \operatorname{weight}(\operatorname{signedGain}(gain), p) = 1).\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Gluing/ZigzagHolonomyCoboundaryCriterion.exists_potential_iff_component_base_holonomy_eq_one` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Thomas Zaslavsky (1989). *Biased graphs. I. Bias, balance, and gains*. DOI: [10.1016/0095-8956(89)90063-4](https://doi.org/10.1016/0095-8956(89)90063-4).

*Commentary.*

Here mk(r) is the weakly connected component of r. The right side tests only the closed zigzag paths at one chosen vertex of each component, while the criterion above tests the closed zigzag paths at every vertex.

If f is a potential, every closed zigzag path at r has weight f(r)^{-1} f(r) = 1, and every component is mk(r) for some vertex r. Conversely, let p be a closed zigzag path at a and r the chosen vertex of the component of a. A zigzag path q from r to a exists, and q followed by p and by the reversal of q is closed at r. Its weight w(q) w(p) w(q)^{-1} is one, hence w(p) = 1, and the criterion above gives a potential.

**Theorem 1.5 (Potentials are parametrized injectively by factors on components).**

$$\begin{gathered}\forall V: \operatorname{Type}, [\operatorname{Quiver}\left(V\right)], \forall G: \operatorname{Type}, [\operatorname{Group}\left(G\right)],\\{}\forall gain: \forall a, b: V, (a \longrightarrow b) \to G,\\{}\forall f: V \to G, (\forall a, b: V, \forall e: a \longrightarrow b, gain(e) = f(a)^{-1} f(b)) \Rightarrow\\{}\{f': V \to G \mid \forall a, b: V, \forall e: a \longrightarrow b, gain(e) = f'(a)^{-1} f'(b)\}\\{}= \operatorname{range}((c: \operatorname{WeaklyConnectedComponent}(V) \to G) \mapsto (a: V) \mapsto c(\operatorname{mk}(a)) f(a))\\{}\land \operatorname{Injective}((c: \operatorname{WeaklyConnectedComponent}(V) \to G) \mapsto (a: V) \mapsto c(\operatorname{mk}(a)) f(a)).\end{gathered}$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Gluing/ZigzagHolonomyCoboundaryCriterion.potentials_eq_range_component_mul_and_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Thomas Zaslavsky (1989). *Biased graphs. I. Bias, balance, and gains*. DOI: [10.1016/0095-8956(89)90063-4](https://doi.org/10.1016/0095-8956(89)90063-4).

*Commentary.*

Here mk(a) is the weakly connected component of a, and the map in both conjuncts sends a factor c on the components to the left translate of the given potential f whose value at a is c(mk(a)) f(a). The set equality says that a function is a potential exactly when it is such a translate, and injectivity says that the factor is determined by the translate; together they give, for every potential, exactly one factor.

If f' is a potential and r is the representative of the component of a, the two telescoped weights of one zigzag path from r to a give f(r)^{-1} f(a) = f'(r)^{-1} f'(a), hence f'(a) = f'(r) f(r)^{-1} f(a), which is the translate by the factor sending each component to f'(r) f(r)^{-1} at its representative r. Conversely, the endpoints of an arrow share a component, and a common left factor cancels in the coboundary of a translate. Two factors c and d with equal translates satisfy c(mk(a)) f(a) = d(mk(a)) f(a), hence agree at mk(a) after cancelling f(a) on the right, and every component is mk(a) for some a.

The factor multiplies on the left because gains are written as f(a)^{-1} f(b). Together with the criterion, the potentials of a balanced gain form a single free orbit, that is a torsor, of the group of functions from components to G acting by left multiplication.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Gluing/ZigzagHolonomyCoboundaryCriterion.exists_potential_iff_closed_zigzag_holonomy_eq_one`
- Truth anchor: `D5/S3/ConceptDynamics/Gluing/ZigzagHolonomyCoboundaryCriterion.exists_potential_iff_component_base_holonomy_eq_one`
- Truth anchor: `D5/S3/ConceptDynamics/Gluing/ZigzagHolonomyCoboundaryCriterion.potential_iff_forall_weight_eq_inv_mul`
- Truth anchor: `D5/S3/ConceptDynamics/Gluing/ZigzagHolonomyCoboundaryCriterion.potentials_eq_range_component_mul_and_injective`
- Truth anchor: `D5/S3/ConceptDynamics/Gluing/ZigzagHolonomyCoboundaryCriterion.signedGain`
- Narrative reference: [D5/S3/ConceptDynamics/Gluing/GlobalFrameCoboundaryCriterion](GlobalFrameCoboundaryCriterion.md)
