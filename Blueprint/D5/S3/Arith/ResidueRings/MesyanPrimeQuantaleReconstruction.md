# Ring reconstruction from submodule order isomorphisms

## Abstract

In rank at least three, the unit line and ordered submodule products recover ring multiplication.

**Theorem 1.1 (The given submodule order isomorphism is induced by a ring equivalence).**

$$\forall (p: \mathbb{N}) [Fact(Nat.Prime(p))] (R: Type u) (S: Type v) [Ring(R)] [Ring(S)] [CharP(R, p)] [CharP(S, p)] , 3 \le Module.rank(ZMod(p), R) \Rightarrow \forall (f: OrderIso(Submodule(ZMod(p), R), Submodule(ZMod(p), S))), f(Submodule.span(ZMod(p), \{(1: R)\})) = Submodule.span(ZMod(p), \{(1: S)\}) \Rightarrow (\forall (P Q: Submodule(ZMod(p), R)), f(P \cdot Q) = f(P) \cdot f(Q)) \Rightarrow \exists (g: RingEquiv(R, S)), \forall (P: Submodule(ZMod(p), R)), f(P) = Submodule.map(AddMonoidHom.toZModLinearMap(p, RingEquiv.toAddMonoidHom(g)), P)$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/ResidueRings/MesyanPrimeQuantaleReconstruction.ringEquiv_of_submodule_iso` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Zachary Mesyan (2026). *Quantales Arising From Rings*. DOI: [10.48550/arXiv.2611.31109](https://doi.org/10.48550/arXiv.2611.31109). URL: <https://arxiv.org/abs/2611.31109v1>.

*Commentary.*

Let R and S be associative unital rings of the same prime characteristic p. The rings may be noncommutative, the carrier universe levels u and v are independent, and rank means cardinal rank over ZMod p, including infinite rank. The hypotheses say that R has rank at least three and that the order isomorphism f carries the line spanned by one to the corresponding line and preserves the ordered products of submodules. A product is the span of all ordered products of elements.

A complement to the unit line gives affine coordinates on the projective points outside that complement. The submodule order isomorphism transports lines and their intersections with the complement. It therefore preserves the directions of the affine chart, giving a linear lift on all singleton spans.

Rescale the lift to carry one to one. For each nonzero left multiplier, preservation of submodule products gives two linear maps that have equal image spans at every input and agree at one. This determines the maps and recovers ordered ring multiplication. The resulting ring equivalence g induces f on every submodule, via the ZMod-linear map obtained from the additive part of g.

## References

- Truth anchor: `D5/S3/Arith/ResidueRings/MesyanPrimeQuantaleReconstruction.ringEquiv_of_submodule_iso`
