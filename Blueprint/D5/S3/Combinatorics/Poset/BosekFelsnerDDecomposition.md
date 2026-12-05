# Odd-spine obstructions to d-decomposition

## Abstract

Odd-spine finite posets excluding the six-point pattern and failing d-decomposability.

**Definition 1.1 (Antichain partition by colors).**

$$\forall Q:Preorder, \forall k:\mathbb{N}, \forall c:Q\Rightarrow \operatorname{Fin}\left(k\right), \operatorname{AntichainColoring}\left(c\right)\iff \forall x,y:Q,x<y\implies \operatorname{c}\left(x\right)\neq \operatorname{c}\left(y\right)$$

*Formalization.* `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.AntichainColoring` (`✓ std3`).

*Citation.* Bartłomiej Bosek, Stefan Felsner, Kolja Knauer, Grzegorz Matecki (2016). *On the Duality of Semiantichains and Unichain Coverings*. DOI: [10.1007/s11083-015-9348-x](https://doi.org/10.1007/s11083-015-9348-x). URL: <https://arxiv.org/abs/1401.1225v1>.

*Commentary.*

For a color map c from an ordered carrier to Fin k, require that x < y implies c(x) differs from c(y) for all points x and y. The fibers are the antichain classes.

**Definition 1.2 (Maximum size of a union of k antichains).**

$$\forall Q:FinitePoset, \forall k:\mathbb{N}, \operatorname{dCount}\left(Q, k\right)=\max_{S\subseteq Q} \operatorname{if}\left(\exists c:S\Rightarrow \operatorname{Fin}\left(k\right), \operatorname{AntichainColoring}\left(c\right), \Vert S\Vert, 0\right)$$

*Formalization.* `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.dCount` (`✓ std3`).

*Citation.* Bartłomiej Bosek, Stefan Felsner, Kolja Knauer, Grzegorz Matecki (2016). *On the Duality of Semiantichains and Unichain Coverings*. DOI: [10.1007/s11083-015-9348-x](https://doi.org/10.1007/s11083-015-9348-x). URL: <https://arxiv.org/abs/1401.1225v1>.

*Commentary.*

Over all subsets S of the finite carrier, take the maximum of the cardinality of S when there exists an antichain coloring S → Fin k, and zero otherwise. Empty fibers give padding.

**Definition 1.3 (Cardinality of an initial union).**

$$\forall Q:FiniteType, \forall h:\mathbb{N}, \forall c:Q\Rightarrow \operatorname{Fin}\left(h\right), \forall k:\mathbb{N}, \operatorname{prefixSize}\left(c, k\right) = \Vert\{x\in Q\mid \operatorname{val}\left(\operatorname{c}\left(x\right)\right)<k\}\Vert$$

*Formalization.* `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.prefixSize` (`✓ std3`).

*Citation.* Bartłomiej Bosek, Stefan Felsner, Kolja Knauer, Grzegorz Matecki (2016). *On the Duality of Semiantichains and Unichain Coverings*. DOI: [10.1007/s11083-015-9348-x](https://doi.org/10.1007/s11083-015-9348-x). URL: <https://arxiv.org/abs/1401.1225v1>.

*Commentary.*

For an ordered coloring c and a natural number k, count the vertices x with the zero-based index c(x) below k.

**Definition 1.4 (d-decomposability).**

$$\forall Q:FinitePoset,\operatorname{DDecomposable}\left(Q\right)\iff\exists c:Q\Rightarrow \operatorname{Fin}\left(\operatorname{height}\left(Q\right)\right), \operatorname{AntichainColoring}\left(c\right)\land (\forall k:\mathbb{N},1\le k\le\operatorname{height}\left(Q\right)\implies\operatorname{prefixSize}\left(c, k\right) = \operatorname{dCount}\left(Q, k\right))$$

*Formalization.* `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.DDecomposable` (`✓ std3`).

*Citation.* Bartłomiej Bosek, Stefan Felsner, Kolja Knauer, Grzegorz Matecki (2016). *On the Duality of Semiantichains and Unichain Coverings*. DOI: [10.1007/s11083-015-9348-x](https://doi.org/10.1007/s11083-015-9348-x). URL: <https://arxiv.org/abs/1401.1225v1>.

*Commentary.*

Set h to the maximum chain cardinality of the finite order. There must exist an antichain coloring c of the full carrier by Fin h for which the prefix size equals dCount at every k from 1 through h.

**Definition 1.5 (Odd-spine carrier).**

$$\forall s,a,b:\mathbb{N},\operatorname{OddSpine}\left(s, a, b\right)=\operatorname{DisjointSum}\left(\operatorname{DisjointSum}\left(\operatorname{Fin}\left(s + 1\right), \operatorname{Fin}\left(b\right)\right), \operatorname{DisjointSum}\left(\operatorname{Fin}\left(s + 1\right), \operatorname{Fin}\left(a\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.OddSpine` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Bartłomiej Bosek, Stefan Felsner, Kolja Knauer, Grzegorz Matecki (2016). *On the Duality of Semiantichains and Unichain Coverings*. DOI: [10.1007/s11083-015-9348-x](https://doi.org/10.1007/s11083-015-9348-x). URL: <https://arxiv.org/abs/1401.1225v1>.

*Commentary.*

For natural numbers s, a, b, take the disjoint sum of Fin(s+1) ⊕ Fin b and Fin(s+1) ⊕ Fin a. These are the lower and upper vertices, respectively.

**Definition 1.6 (Finite odd-spine carrier).**

$$\forall s,a,b:\mathbb{N},\operatorname{Fintype}\left(\operatorname{OddSpine}\left(s, a, b\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.spineFintype` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Bartłomiej Bosek, Stefan Felsner, Kolja Knauer, Grzegorz Matecki (2016). *On the Duality of Semiantichains and Unichain Coverings*. DOI: [10.1007/s11083-015-9348-x](https://doi.org/10.1007/s11083-015-9348-x). URL: <https://arxiv.org/abs/1401.1225v1>.

*Commentary.*

Enumerate the carrier by the finite disjoint sums of its two spine and leaf types.

**Definition 1.7 (Spine order).**

$$\forall s,a,b:\mathbb{N},x,y:\operatorname{OddSpine}\left(s, a, b\right),x\le y\iff x=y\lor \operatorname{SpineOrLeafEdge}\left(x, y\right)$$

*Formalization.* `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.spineOrder` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Bartłomiej Bosek, Stefan Felsner, Kolja Knauer, Grzegorz Matecki (2016). *On the Duality of Semiantichains and Unichain Coverings*. DOI: [10.1007/s11083-015-9348-x](https://doi.org/10.1007/s11083-015-9348-x). URL: <https://arxiv.org/abs/1401.1225v1>.

*Commentary.*

In addition to reflexivity, use exactly the comparisons eᵢ < oⱼ when i=j or i=j+1, e₀ below every left leaf, and every right leaf below oₛ. Every strict comparison goes from the lower side to the upper side.

**Definition 1.8 (The six-point order).**

$$Forbidden = \operatorname{OddSpine}\left(0, 2, 2\right)$$

*Formalization.* `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.Forbidden` (`✓ std3`).

*Citation.* Bartłomiej Bosek, Stefan Felsner, Kolja Knauer, Grzegorz Matecki (2016). *On the Duality of Semiantichains and Unichain Coverings*. DOI: [10.1007/s11083-015-9348-x](https://doi.org/10.1007/s11083-015-9348-x). URL: <https://arxiv.org/abs/1401.1225v1>.

*Commentary.*

Set s=0 and a=b=2. The spine vertices are x₂ and y₂, the right leaves are x₁ and x₃, and the left leaves are y₁ and y₃. The five strict comparisons are xᵢ < y₂ and x₂ < yᵢ for i=1,2,3.

**Definition 1.9 (The question in Section 4.2).**

$$claim\iff \forall Q:\operatorname{FinitePoset}\left(Type\right),\neg \operatorname{Nonempty}\left(\operatorname{OrderEmbedding}\left(Forbidden, Q\right)\right)\implies\operatorname{DDecomposable}\left(Q\right)$$

*Formalization.* `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.claim` (`✓ std3`).

*Citation.* Bartłomiej Bosek, Stefan Felsner, Kolja Knauer, Grzegorz Matecki (2016). *On the Duality of Semiantichains and Unichain Coverings*. DOI: [10.1007/s11083-015-9348-x](https://doi.org/10.1007/s11083-015-9348-x). URL: <https://arxiv.org/abs/1401.1225v1>.

*Commentary.*

For every finite partial order Q, if there is no order embedding of the six-point order into Q, then Q is d-decomposable. Order embeddings preserve and reflect the order, so the image must be an induced subposet.

**Definition 1.10 (Cardinality of a color class).**

$$\forall Q:FiniteType, \forall k:\mathbb{N}, \forall c:Q\Rightarrow \operatorname{Fin}\left(k\right), \forall i:\operatorname{Fin}\left(k\right), \operatorname{partSize}\left(c, i\right) = \Vert\{x\in Q\mid \operatorname{c}\left(x\right)=i\}\Vert$$

*Formalization.* `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.partSize` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Bartłomiej Bosek, Stefan Felsner, Kolja Knauer, Grzegorz Matecki (2016). *On the Duality of Semiantichains and Unichain Coverings*. DOI: [10.1007/s11083-015-9348-x](https://doi.org/10.1007/s11083-015-9348-x). URL: <https://arxiv.org/abs/1401.1225v1>.

*Commentary.*

For a coloring c with values in Fin k and a color i in Fin k, count the vertices x with c(x)=i.

**Theorem 1.11 (The obstruction for every odd spine).**

$$\forall s,a,b:\mathbb{N},1\le s\implies 2\le a\implies 2\le b\implies\operatorname{height}\left(\operatorname{OddSpine}\left(s, a, b\right)\right) = 2\land\neg \operatorname{Nonempty}\left(\operatorname{OrderEmbedding}\left(Forbidden, \operatorname{OddSpine}\left(s, a, b\right)\right)\right)\land\operatorname{dCount}\left(\operatorname{OddSpine}\left(s, a, b\right), 1\right) = a + b + s\land\operatorname{dCount}\left(\operatorname{OddSpine}\left(s, a, b\right), 2\right) = a + b + 2 \cdot s + 2\land (\forall c:\operatorname{OddSpine}\left(s, a, b\right)\Rightarrow \operatorname{Fin}\left(2\right), \operatorname{AntichainColoring}\left(c\right)\implies((\operatorname{partSize}\left(c, 0\right) = b + s + 1\land \operatorname{partSize}\left(c, 1\right) = a + s + 1)\lor(\operatorname{partSize}\left(c, 0\right) = a + s + 1\land \operatorname{partSize}\left(c, 1\right) = b + s + 1))\land\operatorname{dCount}\left(\operatorname{OddSpine}\left(s, a, b\right), 1\right) - \operatorname{max}\left(\operatorname{partSize}\left(c, 0\right), \operatorname{partSize}\left(c, 1\right)\right) = \operatorname{min}\left(a, b\right) - 1)\land \neg \operatorname{DDecomposable}\left(\operatorname{OddSpine}\left(s, a, b\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.oddSpine_counterexamples` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bartłomiej Bosek, Stefan Felsner, Kolja Knauer, Grzegorz Matecki (2016). *On the Duality of Semiantichains and Unichain Coverings*. DOI: [10.1007/s11083-015-9348-x](https://doi.org/10.1007/s11083-015-9348-x). URL: <https://arxiv.org/abs/1401.1225v1>.

*Commentary.*

Let s≥1 and a,b≥2. Attach a left leaves and b right leaves to the endpoints of a path with 2s+1 edges. Orient each edge from the lower side to the upper side. The poset has height two. An embedding of the six-point order needs two adjacent centers with three distinct neighbors each. Only the end vertices can have that many neighbors, and the spine separates them.

Every leaf together with the odd spine vertices other than the right endpoint forms an antichain of size a+b+s. The s interior pairs and one leaf edge at each end give s+2 disjoint comparable pairs. Each pair costs at least one omitted vertex, so this antichain attains d₁. The two sides cover the order, giving d₂=a+b+2s+2.

In any two-antichain partition, the color of one end forces every other color. The part sizes are b+s+1 and a+s+1, in either order. The larger part falls short of d₁ by min(a,b)−1, so the first part cannot attain d₁.

**Theorem 1.12 (The finite induced-exclusion assertion is false).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bartłomiej Bosek, Stefan Felsner, Kolja Knauer, Grzegorz Matecki (2016). *On the Duality of Semiantichains and Unichain Coverings*. DOI: [10.1007/s11083-015-9348-x](https://doi.org/10.1007/s11083-015-9348-x). URL: <https://arxiv.org/abs/1401.1225v1>.

*Commentary.*

At s=1 and a=b=2, the order excludes the six-point pattern, has d₁=5 and d₂=8, and every two-antichain partition has two parts of size four.

The eight-point order is the restriction of Figure 3 in the authors’ CSR 2012 paper to the spine 6–3–8–5 and leaves 1,2,9,10. Increasing both leaf sets equally in their published blow-up gives the equal-leaf subfamily with a three-edge spine. Deleting leaves from a sufficiently large equal blow-up also gives the unequal-leaf cases with that spine length. The paper uses the blow-ups for a product Saks–West gap and poses the induced-exclusion question in Section 4.2.

## References

- Truth anchor: `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.AntichainColoring`
- Truth anchor: `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.DDecomposable`
- Truth anchor: `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.Forbidden`
- Truth anchor: `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.OddSpine`
- Truth anchor: `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.claim`
- Truth anchor: `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.dCount`
- Truth anchor: `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.oddSpine_counterexamples`
- Truth anchor: `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.partSize`
- Truth anchor: `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.prefixSize`
- Truth anchor: `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.result`
- Truth anchor: `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.spineFintype`
- Truth anchor: `D5/S3/Combinatorics/Poset/BosekFelsnerDDecomposition.spineOrder`
- Dependency: [D5/S3/Combinatorics/SweepDimension/FiniteDilworth](../SweepDimension/FiniteDilworth.md)
