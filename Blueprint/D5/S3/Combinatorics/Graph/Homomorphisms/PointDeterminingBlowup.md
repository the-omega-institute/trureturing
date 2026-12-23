# Full homomorphisms from point-determining blowups

## Abstract

A blowup replaces each base vertex with an independent block. When all blocks are inhabited and the base has distinct open neighborhoods, every fiber of a full homomorphism lies within one block.

**Definition 1.1 (Blowup by block sizes).**

$$\forall I : \operatorname{Type}, \forall G : \operatorname{SimpleGraph}\left(I\right), \forall m : I \to \mathbb{N}, \operatorname{blowup}\left(G, m\right) : \operatorname{SimpleGraph}\left(\Sigma_{i \in I} \operatorname{Fin}\left(m\left(i\right)\right)\right) = \operatorname{comap}\left(G, \operatorname{fst}\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/PointDeterminingBlowup.blowup` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ira M. Gessel and Ji Li (2011). *Enumeration of point-determining graphs*. DOI: [10.1016/j.jcta.2010.03.009](https://doi.org/10.1016/j.jcta.2010.03.009). URL: <https://arxiv.org/abs/0705.0042v2>.

*Commentary.*

The vertex set consists of pairs of a base vertex and an element of its block. The pullback along the first projection makes adjacency depend only on the two base vertices. The definition permits empty blocks.

**Definition 1.2 (Nonempty fiber sizes).**

$$\forall X, W : \operatorname{Type}, \operatorname{Finite}\left(X\right) \longrightarrow \forall f : X \to W, \operatorname{fiberSizes}\left(f\right) = \{\{ \lvert \{ x \in X \mid f\left(x\right) = w \} \rvert \mid w \in \operatorname{im}\left(f\right) \}\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Homomorphisms/PointDeterminingBlowup.fiberSizes` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each image vertex contributes one part. Equal fiber cardinalities appear with multiplicity.

**Theorem 1.3 (Fibers refine the blocks).**

$$\forall X, I, W : \operatorname{Type}, \forall G : \operatorname{SimpleGraph}\left(I\right), H : \operatorname{SimpleGraph}\left(W\right), \forall p : X \to I, f : X \to W, \forall x,y \in X, \operatorname{Surjective}\left(p\right) \land \operatorname{PointDetermining}\left(G\right) \land \operatorname{comap}\left(H, f\right) = \operatorname{comap}\left(G, p\right) \land f\left(x\right) = f\left(y\right) \longrightarrow p\left(x\right) = p\left(y\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/PointDeterminingBlowup.eq_block_of_image_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ira M. Gessel and Ji Li (2011). *Enumeration of point-determining graphs*. DOI: [10.1016/j.jcta.2010.03.009](https://doi.org/10.1016/j.jcta.2010.03.009). URL: <https://arxiv.org/abs/0705.0042v2>.

*Commentary.*

Gessel and Li describe the inhabited blocks as the equal-open-neighborhood classes in the proof of Theorem 2.2. A full homomorphism puts equal images in the same neighborhood class. A surjective projection and point determination identify their block index.

**Theorem 1.4 (Image size and the equality case).**

$$\forall I, W : \operatorname{Type}, \forall G : \operatorname{SimpleGraph}\left(I\right), H : \operatorname{SimpleGraph}\left(W\right), \forall m : I \to \mathbb{N}, f : \Sigma_{i \in I} \operatorname{Fin}\left(m\left(i\right)\right) \to W, \operatorname{Finite}\left(I\right) \land (\forall i \in I, 0 < m\left(i\right)) \land \operatorname{PointDetermining}\left(G\right) \land \operatorname{comap}\left(H, f\right) = \operatorname{blowup}\left(G, m\right) \longrightarrow \lvert I \rvert \leq \lvert \operatorname{im}\left(f\right) \rvert \land (\lvert \operatorname{im}\left(f\right) \rvert = \lvert I \rvert \longrightarrow \operatorname{fiberSizes}\left(f\right) = \{\{ m\left(i\right) \mid i \in I \}\})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/PointDeterminingBlowup.blowup_fiberSizes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every block is inhabited. Each used target vertex has a unique block index, giving a surjection from the image onto the base. Equal cardinalities make it bijective and recover the prescribed multiset of sizes.

**Theorem 1.5 (An induced embedding realizes the prescribed sizes).**

$$\forall I, W : \operatorname{Type}, \forall G : \operatorname{SimpleGraph}\left(I\right), H : \operatorname{SimpleGraph}\left(W\right), \forall m : I \to \mathbb{N}, e : \operatorname{IndEmb}\left(G, H\right), \operatorname{Finite}\left(I\right) \land \operatorname{Finite}\left(W\right) \land (\forall i \in I, 0 < m\left(i\right)) \longrightarrow 0 < \lvert \{ f : \Sigma_{i \in I} \operatorname{Fin}\left(m\left(i\right)\right) \to W \mid \operatorname{comap}\left(H, f\right) = \operatorname{blowup}\left(G, m\right) \land \operatorname{fiberSizes}\left(f\right) = \{\{ m\left(i\right) \mid i \in I \}\} \} \rvert$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Homomorphisms/PointDeterminingBlowup.blowup_fiberSizes_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Compose the first projection with the induced embedding. Pulling back the target recovers the blowup, and the image fibers are exactly the inhabited blocks. This construction uses the embedding and positive block sizes independently of point determination.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/PointDeterminingBlowup.blowup`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/PointDeterminingBlowup.blowup_fiberSizes`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/PointDeterminingBlowup.blowup_fiberSizes_pos`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/PointDeterminingBlowup.eq_block_of_image_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/Homomorphisms/PointDeterminingBlowup.fiberSizes`
