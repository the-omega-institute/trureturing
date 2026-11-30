# A strict compatible-fort transversal gap

## Abstract

A seventeen-vertex graph separates real graph-pattern nullity from compatible-fort transversal size.

Deaett, Furst, Hutchens and Mitchell recall in Section 5 of arXiv:2611.01102v1 whether a graph can have strictly smaller combinatorially symmetric maximum nullity than its compatible-fort transversal parameter. They attribute the question to Furst, Hutchens, Mitchell and Zhang, Question 3.05 of Compatible forts and maximum nullity of a graph.

**Definition 1.1 (Vertex type).**

$$V = \operatorname{DisjointSum}\left(\operatorname{Fin}\left(7\right), \operatorname{Fin}\left(10\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Louis Deaett, Veronika Furst, John Hutchens, and Lon Mitchell (2026). *A matroid characterization of the combinatorially symmetric maximum nullity of a graph*. DOI: [10.48550/arXiv.2611.01102](https://doi.org/10.48550/arXiv.2611.01102). URL: <https://arxiv.org/abs/2611.01102v1>.

*Commentary.*

The left side consists of seven points. The right side consists of seven original lines and three distinct additional line vertices.

**Definition 1.2 (Binary adjacency).**

$$\left(\forall v \in V,\; \forall w \in V,\; \left(\left(\operatorname{point}\left(v\right) \land \operatorname{point}\left(w\right)\right) \lor \left(\operatorname{line}\left(v\right) \land \operatorname{line}\left(w\right)\right)\right) \Rightarrow \operatorname{B}\left(v, w\right) = 0\right) \land \left(\forall p \in \operatorname{Fin}\left(7\right),\; \forall l \in \operatorname{Fin}\left(10\right),\; \operatorname{B}\left(\operatorname{inl}\left(p\right), \operatorname{inr}\left(l\right)\right) = \operatorname{dot}\left(\operatorname{label}\left(p\right), \operatorname{label}\left(l\right)\right) \land \operatorname{B}\left(\operatorname{inr}\left(l\right), \operatorname{inl}\left(p\right)\right) = \operatorname{dot}\left(\operatorname{label}\left(p\right), \operatorname{label}\left(l\right)\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap.binaryAdjacency` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Louis Deaett, Veronika Furst, John Hutchens, and Lon Mitchell (2026). *A matroid characterization of the combinatorially symmetric maximum nullity of a graph*. DOI: [10.48550/arXiv.2611.01102](https://doi.org/10.48550/arXiv.2611.01102). URL: <https://arxiv.org/abs/2611.01102v1>.

*Commentary.*

The points and original lines are each labelled by the nonzero binary triples, in numeric order with the least significant bit first. The additional lines repeat the three coordinate unit labels in order. The dot product takes place in the binary field.

**Definition 1.3 (Dot-product graph).**

$$\forall v \in V,\; \forall w \in V,\; \operatorname{Adj}\left(G, v, w\right) \Leftrightarrow \operatorname{B}\left(v, w\right) = 1$$

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap.graph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Louis Deaett, Veronika Furst, John Hutchens, and Lon Mitchell (2026). *A matroid characterization of the combinatorially symmetric maximum nullity of a graph*. DOI: [10.48550/arXiv.2611.01102](https://doi.org/10.48550/arXiv.2611.01102). URL: <https://arxiv.org/abs/2611.01102v1>.

*Commentary.*

The binary matrix is symmetric and vanishes on both same-side blocks.

**Definition 1.4 (Nonzero kernel supports).**

$$kernelForts = \{\operatorname{support}\left(x\right) \mid x \in \operatorname{ker}\left(B\right), x \ne 0\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap.kernelForts` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Louis Deaett, Veronika Furst, John Hutchens, and Lon Mitchell (2026). *A matroid characterization of the combinatorially symmetric maximum nullity of a graph*. DOI: [10.48550/arXiv.2611.01102](https://doi.org/10.48550/arXiv.2611.01102). URL: <https://arxiv.org/abs/2611.01102v1>.

*Commentary.*

Take the vertex support of every nonzero vector in the kernel of binary adjacency.

**Theorem 1.5 (Binary kernel dimension).**

$$\operatorname{finrank}\left(\mathbb{F}_{2}, \operatorname{ker}\left(B\right)\right) = 11$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap.binary_nullity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Louis Deaett, Veronika Furst, John Hutchens, and Lon Mitchell (2026). *A matroid characterization of the combinatorially symmetric maximum nullity of a graph*. DOI: [10.48550/arXiv.2611.01102](https://doi.org/10.48550/arXiv.2611.01102). URL: <https://arxiv.org/abs/2611.01102v1>.

*Commentary.*

The two incidence blocks factor through the three binary coordinates, so the whole adjacency matrix has rank at most six. The rows and columns for the original coordinate vertices give an identity minor after swapping the two column blocks. This gives rank six and kernel dimension eleven.

**Theorem 1.6 (A compatible collection of forts).**

$$kernelForts \subseteq \operatorname{forts}\left(G\right) \land \operatorname{IsCompatible}\left(kernelForts\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap.kernel_forts_compatible` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Louis Deaett, Veronika Furst, John Hutchens, and Lon Mitchell (2026). *A matroid characterization of the combinatorially symmetric maximum nullity of a graph*. DOI: [10.48550/arXiv.2611.01102](https://doi.org/10.48550/arXiv.2611.01102). URL: <https://arxiv.org/abs/2611.01102v1>.

*Commentary.*

A single neighbor in a support would make the corresponding adjacency product coordinate equal one. For distinct supports, the difference of the binary vectors is nonzero and vanishes at every common support vertex.

**Theorem 1.7 (Every hitting set has size at least eleven).**

$$\forall H \in \operatorname{Finset}\left(V\right),\; \left(\forall F \in \operatorname{Finset}\left(V\right),\; F \in kernelForts \Rightarrow \operatorname{Nonempty}\left(\operatorname{inter}\left(H, F\right)\right)\right) \Rightarrow 11 \le \operatorname{card}\left(H\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap.kernel_forts_hitting_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Louis Deaett, Veronika Furst, John Hutchens, and Lon Mitchell (2026). *A matroid characterization of the combinatorially symmetric maximum nullity of a graph*. DOI: [10.48550/arXiv.2611.01102](https://doi.org/10.48550/arXiv.2611.01102). URL: <https://arxiv.org/abs/2611.01102v1>.

*Commentary.*

Restriction of the binary kernel to the hitting set is injective. A nonzero vector in the kernel of this restriction would have a support disjoint from the hitting set.

**Theorem 1.8 (Every real pattern matrix has rank at least seven).**

$$\forall A \in \operatorname{Matrix}\left(V, V, \mathbb{R}\right),\; \operatorname{HasGraphPattern}\left(G, \mathbb{R}, A\right) \Rightarrow 7 \le \operatorname{rank}\left(A\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap.graph_pattern_rank_lower_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Louis Deaett, Veronika Furst, John Hutchens, and Lon Mitchell (2026). *A matroid characterization of the combinatorially symmetric maximum nullity of a graph*. DOI: [10.48550/arXiv.2611.01102](https://doi.org/10.48550/arXiv.2611.01102). URL: <https://arxiv.org/abs/2611.01102v1>.

*Acknowledgement.* Francesco Barioli, Shaun M. Fallat, H. Tracy Hall, Daniel Hershkowitz, Leslie Hogben, Hein van der Holst, and Bryan Shader (2009). *On the Minimum Rank of Not Necessarily Symmetric Matrices: A Preliminary Study*. DOI: [10.13001/1081-3810.1300](https://doi.org/10.13001/1081-3810.1300). URL: <https://journals.uwyo.edu/index.php/ela/article/view/601>.

*Commentary.*

Barioli et al., Example 4.3, give real minimum rank four for the Fano complement pattern. Their Proposition 4.2 gives the rank gain from a column with a single nonzero. In the Lean proof, if the original line-to-point block had rank at most three, its three unit rows would determine all columns. In the pivot coordinates, each two-coordinate column and the corresponding pair of coordinates of column seven lie in the same one-dimensional kernel on the matching pair row. Row seven annihilates each two-coordinate column. It would therefore vanish on each of the three pairs of coordinates of column seven separately. The three pair sums force all three terms to be zero over the reals, contrary to the prescribed nonzeros. Appending the three unit point rows and three additional line columns adds an invertible diagonal block below a zero block. Its three pivots increase the rank lower bound by three.

**Theorem 1.9 (A strict gap on seventeen vertices).**

$$\exists G \in \operatorname{SimpleGraph}\left(V\right),\; \exists C \in \operatorname{Finset}\left(\operatorname{Finset}\left(V\right)\right),\; C \subseteq \operatorname{forts}\left(G\right) \land \left(\operatorname{IsCompatible}\left(C\right) \land \left(\forall A \in \operatorname{Matrix}\left(V, V, \mathbb{R}\right),\; \forall H \in \operatorname{Finset}\left(V\right),\; \operatorname{HasGraphPattern}\left(G, \mathbb{R}, A\right) \Rightarrow \left(\left(\forall F \in \operatorname{Finset}\left(V\right),\; F \in C \Rightarrow \operatorname{Nonempty}\left(\operatorname{inter}\left(H, F\right)\right)\right) \Rightarrow \operatorname{finrank}\left(\mathbb{R}, \operatorname{ker}\left(A\right)\right) < \operatorname{card}\left(H\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap.strict_gap` (`✓ std3`). ∎

*Resolves.* `Problems/deaett-furst-hutchens-mitchell-compatible-fort-transversal-gap` (proved) by `D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap.strict_gap`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"deaett-furst-hutchens-mitchell-compatible-fort-transversal-gap","declaration_gid":"D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap.strict_gap","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Louis Deaett, Veronika Furst, John Hutchens, and Lon Mitchell (2026). *A matroid characterization of the combinatorially symmetric maximum nullity of a graph*. DOI: [10.48550/arXiv.2611.01102](https://doi.org/10.48550/arXiv.2611.01102). URL: <https://arxiv.org/abs/2611.01102v1>.

*Commentary.*

This work constructs the explicit bipartite witness and verifies the strict gap in Lean. The rank bound gives real nullity at most ten for every matrix of the graph pattern. Every hitting set of the displayed compatible collection has size at least eleven. The pattern prescribes nonzero entries for every ordered adjacent pair and zero entries for every ordered off-diagonal nonedge. Diagonal entries are arbitrary.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap.Vertex`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap.binaryAdjacency`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap.binary_nullity`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap.graph`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap.graph_pattern_rank_lower_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap.kernelForts`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap.kernel_forts_compatible`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap.kernel_forts_hitting_lower_bound`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/BinaryDotProductGap.strict_gap`
- Dependency: [D5/S3/Combinatorics/Graph/Forts/CompatibleCollections](CompatibleCollections.md)
- Dependency: [D5/S3/Combinatorics/Graph/FullSpark/PatternRealization](../FullSpark/PatternRealization.md)
