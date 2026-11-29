# The paired digraph m-ary evolution algebra

## Abstract

A paired digraph gives a simple perfect m-ary evolution algebra with an explicit field-valued automorphism group.

Let K be a field and Γ a finite directed relation on V. Tag(V) is the disjoint union of two copies of V. The carrier is the space of K-valued functions on Tag(V). Its coordinate basis b has vectors eᵥ and fᵥ on the first and second copies. The arity m gives the slot type Fin(m).

**Definition 1.1 (Multiplication on the paired coordinate space).**

$$\mu_{m}: {{K}^{\operatorname{Tag}\left(V\right)}}^{m} \to {K}^{\operatorname{Tag}\left(V\right)}$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra.graphProduct` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

The map is the sum over basis coordinates i of the product of the m input coordinates at i times the prescribed constant basis product at i. These output vectors are obtained by transporting the coordinate basis along (x, y) ↦ ((I + N)x + y, x), where N sums incoming coordinates along arrows. The inverse sends (u, v) to (v, u − (I + N)v).

**Theorem 1.2 (The first copy).**

$$0 < m \Rightarrow \left(\forall v \in V,\; \left(\mu_{m}\right)\left(\operatorname{const}\left(e_{v}\right)\right) = e_{v} + f_{v} + \sum_{v \to w} e_{w}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra.graphProduct_e` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

For m > 0, const(eᵥ) is the input tuple with eᵥ in every slot. The sum uses the out-neighbors of v.

**Theorem 1.3 (The second copy).**

$$0 < m \Rightarrow \left(\forall v \in V,\; \left(\mu_{m}\right)\left(\operatorname{const}\left(f_{v}\right)\right) = e_{v}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra.graphProduct_f` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

For m > 0, the constant tuple of fᵥ multiplies to its partner eᵥ.

**Theorem 1.4 (Mixed basis products vanish).**

$$\forall t \in \operatorname{Fin}\left(m\right) \to \operatorname{Tag}\left(V\right),\; \left(\exists j \in \operatorname{Fin}\left(m\right),\; \exists k \in \operatorname{Fin}\left(m\right),\; t\left(j\right) \ne t\left(k\right)\right) \Rightarrow \left(\mu_{m}\right)\left(b \circ t\right) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra.graphProduct_mixed` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Every coordinate has a zero input factor whenever two basis labels differ.

**Theorem 1.5 (Symmetry of the product).**

$$\forall s \in \operatorname{Perm}\left(\operatorname{Fin}\left(m\right)\right),\; \forall x \in \operatorname{Fin}\left(m\right) \to {K}^{\operatorname{Tag}\left(V\right)},\; \left(\mu_{m}\right)\left(x \circ s\right) = \left(\mu_{m}\right)\left(x\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra.graphProduct_symmetric` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Permuting the input slots preserves each coordinate product.

**Theorem 1.6 (Products span the carrier).**

$$0 < m \Rightarrow \operatorname{span}\left(K, \operatorname{range}\left(\mu_{m}\right)\right) = {K}^{\operatorname{Tag}\left(V\right)}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra.perfect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

For m > 0, each transported basis vector occurs as a constant basis product.

**Theorem 1.7 (Monomiality over every field).**

$$\left(2 \le m \land \left(\operatorname{LinearIndependent}\left(K, c\right) \land f \in \operatorname{Aut}\left(\operatorname{diagonal}\left(b, c, m\right)\right)\right)\right) \Rightarrow \left(\exists p \in \operatorname{Perm}\left(I\right),\; \exists a \in I \to K,\; \forall i \in I,\; a\left(i\right) \ne 0 \land f\left(b\left(i\right)\right) = a\left(i\right) \cdot b\left(p\left(i\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra.monomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Here I is any finite basis index set, b is a basis of any K-vector space, and m ≥ 2. The diagonal product has constant products c and zero mixed products. Its automorphisms are linear equivalences preserving the entire multilinear map. A row with two nonzero entries would give a mixed tuple whose image product has a nonzero coefficient of an independent constant product. Invertibility supplies every row and column with a nonzero entry. The permutation p sends each input index to its output index.

**Theorem 1.8 (Simplicity under directed connectivity).**

$$\operatorname{IsSimple}\left(\mu_{m}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra.simple` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Assume m ≥ 2 and Γ is nonempty, loopless and strongly connected. An ideal absorbs any product with an input in the ideal. Inserting one nonzero ideal element and filling the other slots with a basis vector isolates a nonzero multiple of a constant basis product. The partner edges and directed paths force all constant products into the ideal, which then equals the carrier. The product span is nonzero.

**Definition 1.9 (The full field-valued group and its actual action).**

$$\begin{aligned}e: \operatorname{RootsOfUnity}\left(m - 1, K\right) \times \operatorname{Aut}\left(\Gamma\right) \sim \operatorname{Aut}\left(\mu_{m}\right)_{K}\\\forall z \in \operatorname{RootsOfUnity}\left(m - 1, K\right),\; \forall s \in \operatorname{Aut}\left(\Gamma\right),\; \forall x \in {K}^{\operatorname{Tag}\left(V\right)},\; \forall j \in \operatorname{Tag}\left(V\right),\; e\left(z, s\right)\left(x, j\right) = z \cdot x\left({\operatorname{pair}\left(s\right)}^{-1}\left(j\right)\right)\\\forall z \in \operatorname{RootsOfUnity}\left(m - 1, K\right),\; \forall s \in \operatorname{Aut}\left(\Gamma\right),\; \forall i \in \operatorname{Tag}\left(V\right),\; e\left(z, s\right)\left(b_{i}\right) = z \cdot b_{\operatorname{pair}\left(s\right)\left(i\right)}\end{aligned}$$

*Formalization.* `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra.automorphismMulEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ivan Kaygorodov; Cándido Martín González; Antonio Viruel (2026). *Evolution algebras: a survey of results and a list of open problems*. DOI: [10.48550/arXiv.2610.22248](https://doi.org/10.48550/arXiv.2610.22248). URL: <https://arxiv.org/abs/2610.22248v1>.

*Commentary.*

Assume m ≥ 2 and Γ is nonempty, loopless and strongly connected. The isomorphism e takes a scalar root z with z^(m−1) = 1 and a directed graph permutation s. The paired permutation applies s to both tagged copies. The two action equations hold for every root, graph permutation, vector x and appropriate basis or coordinate index. A monomial automorphism preserves the support of the constant products. The added loops identify the first copy, and the matching forces the same permutation on the second copy. The loop equations give a^m = a at each first-copy scale. The matching and directed paths make all scales common. The displayed actions give all automorphisms and determine both factors uniquely.

This answers the field-valued classification for the paired construction in Survey Question 43's second interrogative. The functor over arbitrary commutative K-algebras, including nonreduced algebras, and the corresponding universality question remain open here.

## References

- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra.automorphismMulEquiv`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra.graphProduct`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra.graphProduct_e`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra.graphProduct_f`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra.graphProduct_mixed`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra.graphProduct_symmetric`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra.monomial`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra.perfect`
- Truth anchor: `D5/S3/QuadraticForms/EvolutionAlgebras/PairedDigraphEvolutionAlgebra.simple`
- Dependency: [D5/S3/FiniteGroups/SuccessorQuotient](../../FiniteGroups/SuccessorQuotient.md)
