# The forward implication of Hooshmand's §1.4(g2)

## Abstract

Exhaustive nonstabilizing left differences force countably infinite maximal right subfactors.

**Theorem 1.1 (Attained singleton spectrum and both right subindices).**

$$\forall (G: \operatorname{Type} u) [\operatorname{Group}\left(G\right)] [\operatorname{Countable}\left(G\right)] [\operatorname{Infinite}\left(G\right)], \forall (A: \operatorname{Set}\left(G\right)), (\operatorname{Nonempty}\left(A\right)) \Rightarrow ((\{x: G \mid \exists (n: \mathbb{N}), (0 < n) \land (x \in \operatorname{iter}\left(A, n\right))\} = \operatorname{univ}\left(G\right)) \Rightarrow ((\forall (n: \mathbb{N}), \operatorname{iter}\left(A, n\right) \ne \operatorname{iter}\left(A, n + 1\right)) \Rightarrow ((\{c: \operatorname{Cardinal} u \mid \exists (B: \operatorname{Set}\left(G\right)), ((\operatorname{Injective}\left((\lambda p: \operatorname{Subtype}\left(A\right) \times \operatorname{Subtype}\left(B\right), \operatorname{val}\left(p.1\right) \cdot \operatorname{val}\left(p.2\right))\right)) \land (\forall (C: \operatorname{Set}\left(G\right)), (B \subseteq C) \Rightarrow ((\operatorname{Injective}\left((\lambda p: \operatorname{Subtype}\left(A\right) \times \operatorname{Subtype}\left(C\right), \operatorname{val}\left(p.1\right) \cdot \operatorname{val}\left(p.2\right))\right)) \Rightarrow (C \subseteq B)))) \land (\operatorname{mk}\left(\operatorname{Subtype}\left(B\right)\right) = c)\} = \{\operatorname{aleph}_{0}\}) \land ((\operatorname{sSup}\left(\operatorname{cardinalSpectrum}\left(A\right)\right) = \operatorname{aleph}_{0}) \land (\operatorname{sInf}\left(\operatorname{cardinalSpectrum}\left(A\right)\right) = \operatorname{aleph}_{0})))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/Additive/HooshmandG2Forward.result` (`✓ std3`). ∎

*Resolves.* `Problems/hooshmand-2026-g2-forward` (proved) by `D5/S3/Arith/Additive/HooshmandG2Forward.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"hooshmand-2026-g2-forward","declaration_gid":"D5/S3/Arith/Additive/HooshmandG2Forward.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Mohammad Hadi Hooshmand (2026). *Subindices and subfactors of infinite groups and numbers*. DOI: [10.48550/arXiv.2604.08724](https://doi.org/10.48550/arXiv.2604.08724). URL: <https://arxiv.org/abs/2604.08724v1>.

*Commentary.*

The result uses the definitions from HooshmandG1Refutation. The recurrence is $(\operatorname{iter}\left(A, 0\right) = A) \land (\forall (n: \mathbb{N}), \operatorname{iter}\left(A, n + 1\right) = (\operatorname{iter}\left(A, n\right))^{-1} \cdot \operatorname{iter}\left(A, n\right))$ as in §1.1. The cover in the parent question (g) ranges over strictly positive indices. The requirement that consecutive terms differ starts at index zero. By well-ordering of the natural numbers, this requirement says that there is no least consecutive-equality index. The cardinality of B is the cardinality of its subtype. Equality with the singleton includes attainment. The supremum and infimum are the two right subindices of §1.2. Their common value gives the right index in the forward direction of §1.4(g2).

Every positive iterate contains the identity and is invariant under inversion. The identity makes the positive iterates increasing. Hooshmand's collision test in Eq. (1) gives D₁B = G for a maximal direct right subset B. A point outside the product could be inserted without a collision, using inversion invariance for the reversed order. More generally, if finitely many right translates D₁b cover G, exhaustiveness puts all the translating elements into one common positive level Dₘ, which also contains D₁. The ordered product D₁B lies in DₘDₘ = Dₘ₊₁. Then Dₘ₊₁ is the whole group and equals Dₘ₊₂, contradicting the hypothesis.

Proposition 2.18(c) and Corollary 2.21 give the countable consequence when D₁ has no finite right-translate cover. The Lean proof obtains exactly the needed cover contradiction for finite maximal right subsets. It applies Zorn's lemma to direct right subsets, since any two points of a chain union lie in a common member and satisfy the collision test there. Every maximal right subset is therefore infinite and countable, and at least one exists.

## References

- Truth anchor: `D5/S3/Arith/Additive/HooshmandG2Forward.result`
- Dependency: [D5/S3/Arith/Additive/HooshmandG1Refutation](HooshmandG1Refutation.md)
