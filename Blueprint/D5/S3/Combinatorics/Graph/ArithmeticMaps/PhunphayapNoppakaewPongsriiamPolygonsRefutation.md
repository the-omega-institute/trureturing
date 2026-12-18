# Question 9 on arithmetic graph polygons has a negative answer in general

## Abstract

The arithmetic successor has cofinite range and has no directed polygons of any fixed length at least three.

**Definition 1.1 (The arithmetic graph on positive integers).**

$$\forall g \in \mathbb{N}^{+} \to \mathbb{N},\; \forall x \in \mathbb{N}^{+},\; \forall y \in \mathbb{N}^{+},\; (\operatorname{Digraph}.\operatorname{Adj}\left(\operatorname{arithmeticGraph}\left(g\right), x, y\right)) \Leftrightarrow (\exists m \in \mathbb{N}^{+},\; ((x : \mathbb{N}) \mid (m : \mathbb{N})) \land (g\left(m\right) = (y : \mathbb{N})))$$

*Formalization.* `D5/S3/Combinatorics/Graph/ArithmeticMaps/PhunphayapNoppakaewPongsriiamPolygonsRefutation.arithmeticGraph` (`✓ std3`).

*Citation.* P. N. Phunphayap; P. Noppakaew; P. Pongsriiam (2023). *Directed graphs of integers with arcs determined by an arithmetic function*. DOI: [10.61091/um124-06](https://doi.org/10.61091/um124-06). URL: <https://arxiv.org/abs/2303.13017v1>.

*Commentary.*

Page 2 of arXiv:2303.13017v1 defines a g-arc from positive x to positive y by the existence of a positive multiple m of x with g(m)=y. The domain of the arithmetic function is the positive naturals and its codomain is the nonnegative naturals, as in the page 2 range condition. Mathlib's Digraph represents the directed adjacency relation, including possible loops. PNat.dvd_iff identifies positive-natural divisibility with ordinary natural divisibility; the cast in the formula gives the underlying natural value.

**Definition 1.2 (Successor of a cyclic index).**

$$\forall n \in \mathbb{N},\; \forall i \in \operatorname{Fin}\left(n\right),\; \operatorname{Fin}.\operatorname{val}\left(\operatorname{cyclicNext}\left(i\right)\right) = \operatorname{Nat}.\operatorname{mod}\left(\operatorname{Fin}.\operatorname{val}\left(i\right) + 1, n\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/ArithmeticMaps/PhunphayapNoppakaewPongsriiamPolygonsRefutation.cyclicNext` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* P. N. Phunphayap; P. Noppakaew; P. Pongsriiam (2023). *Directed graphs of integers with arcs determined by an arithmetic function*. DOI: [10.61091/um124-06](https://doi.org/10.61091/um124-06). URL: <https://arxiv.org/abs/2303.13017v1>.

*Commentary.*

For i in Fin n the index i has natural value between zero and n-1. Its successor has value (i+1) modulo n, so the last index returns to zero. An input i provides the proof that n is positive.

**Definition 1.3 (Closed directed tuples).**

$$\forall V \in \operatorname{Type}^*,\; \forall G \in \operatorname{Digraph}\left(V\right),\; \forall n \in \mathbb{N},\; \forall v \in \operatorname{Fin}\left(n\right) \to V,\; (\operatorname{ClosedTuple}\left(G, v\right)) \Leftrightarrow (\forall i \in \operatorname{Fin}\left(n\right),\; \operatorname{Digraph}.\operatorname{Adj}\left(G, v\left(i\right), v\left(\operatorname{cyclicNext}\left(i\right)\right)\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/ArithmeticMaps/PhunphayapNoppakaewPongsriiamPolygonsRefutation.ClosedTuple` (`✓ std3`).

*Citation.* P. N. Phunphayap; P. Noppakaew; P. Pongsriiam (2023). *Directed graphs of integers with arcs determined by an arithmetic function*. DOI: [10.61091/um124-06](https://doi.org/10.61091/um124-06). URL: <https://arxiv.org/abs/2303.13017v1>.

*Commentary.*

Page 11 defines a triangle as a triple with edges from the first to the second, the second to the third, and the third to the first. For n at least three, the source defines an n-polygon by every consecutive directed edge and the last-to-first edge. The cyclic index formula expresses exactly these edges. The domain Fin n indexes ordered tuples, and repeated vertices are allowed by the printed definition.

**Definition 1.4 (The set of all polygons of a fixed length).**

$$\forall g \in \mathbb{N}^{+} \to \mathbb{N},\; \forall n \in \mathbb{N},\; \operatorname{polygons}\left(g, n\right) = \{v : \operatorname{Fin}\left(n\right) \to \mathbb{N}^{+} \mid \operatorname{ClosedTuple}\left(\operatorname{arithmeticGraph}\left(g\right), v\right)\}$$

*Formalization.* `D5/S3/Combinatorics/Graph/ArithmeticMaps/PhunphayapNoppakaewPongsriiamPolygonsRefutation.polygons` (`✓ std3`).

*Citation.* P. N. Phunphayap; P. Noppakaew; P. Pongsriiam (2023). *Directed graphs of integers with arcs determined by an arithmetic function*. DOI: [10.61091/um124-06](https://doi.org/10.61091/um124-06). URL: <https://arxiv.org/abs/2303.13017v1>.

*Commentary.*

For a fixed arithmetic function g and natural length n, the set contains every ordered tuple of positive vertices satisfying ClosedTuple in arithmeticGraph g. The question only uses lengths n at least three, including triangles at length three.

**Definition 1.5 (The affirmative general reading of Question 9).**

$$(\operatorname{claim}) \Leftrightarrow (\forall g \in \mathbb{N}^{+} \to \mathbb{N},\; ((\operatorname{Function}.\operatorname{Surjective}\left(g\right)) \lor (\operatorname{Set}.\operatorname{Finite}\left((\operatorname{Set}.\operatorname{range}\left(g\right))^{c}\right))) \Rightarrow (\forall n \in \mathbb{N},\; (3 \le n) \Rightarrow (\operatorname{Set}.\operatorname{Infinite}\left(\operatorname{polygons}\left(g, n\right)\right))))$$

*Formalization.* `D5/S3/Combinatorics/Graph/ArithmeticMaps/PhunphayapNoppakaewPongsriiamPolygonsRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* P. N. Phunphayap; P. Noppakaew; P. Pongsriiam (2023). *Directed graphs of integers with arcs determined by an arithmetic function*. DOI: [10.61091/um124-06](https://doi.org/10.61091/um124-06). URL: <https://arxiv.org/abs/2303.13017v1>.

*Commentary.*

Question 9, p. 11, asks: “Are there infinitely many triangles or n-polygons in G?” The introduction, p. 2, restricts g to arithmetic functions that are surjective or have range a cofinite subset of the nonnegative naturals. The complete affirmative claim quantifies over every such function, and every fixed n at least three, and requires the set of ordered polygons at that length to be infinite. The source's separate mention of triangles is the n=3 case.

**Theorem 1.6 (A cofinite-range arithmetic function without polygons).**

$$\neg (\forall g \in \mathbb{N}^{+} \to \mathbb{N},\; ((\operatorname{Function}.\operatorname{Surjective}\left(g\right)) \lor (\operatorname{Set}.\operatorname{Finite}\left((\operatorname{Set}.\operatorname{range}\left(g\right))^{c}\right))) \Rightarrow (\forall n \in \mathbb{N},\; (3 \le n) \Rightarrow (\operatorname{Set}.\operatorname{Infinite}\left(\operatorname{polygons}\left(g, n\right)\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ArithmeticMaps/PhunphayapNoppakaewPongsriiamPolygonsRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/phunphayap-noppakaew-pongsriiam-2023-arithmetic-polygons` (refuted) by `D5/S3/Combinatorics/Graph/ArithmeticMaps/PhunphayapNoppakaewPongsriiamPolygonsRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"phunphayap-noppakaew-pongsriiam-2023-arithmetic-polygons","declaration_gid":"D5/S3/Combinatorics/Graph/ArithmeticMaps/PhunphayapNoppakaewPongsriiamPolygonsRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* P. N. Phunphayap; P. Noppakaew; P. Pongsriiam (2023). *Directed graphs of integers with arcs determined by an arithmetic function*. DOI: [10.61091/um124-06](https://doi.org/10.61091/um124-06). URL: <https://arxiv.org/abs/2303.13017v1>.

*Commentary.*

Take g(m)=m+1 on the positive naturals. Its range is exactly the naturals at least two, so the complement in the codomain is {0,1}, a finite set. For every g-arc x to y, a positive witness m has x dividing m, hence x ≤ m and y=m+1>x.

Any nonempty finite tuple has a vertex of maximum natural value. The outgoing edge from that vertex to its cyclic successor would strictly increase the value, contradicting maximality. For this one function every set of polygons of length n≥3 is therefore empty. The affirmative claim would require the empty triangle set to be infinite. The Lean declaration is the literal negation of claim.

The refutation uses the permitted cofinite-range branch. The surjective-only variant and the cases of the four individual functions s_b, τ, ω and Ω are separate questions.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ArithmeticMaps/PhunphayapNoppakaewPongsriiamPolygonsRefutation.ClosedTuple`
- Truth anchor: `D5/S3/Combinatorics/Graph/ArithmeticMaps/PhunphayapNoppakaewPongsriiamPolygonsRefutation.arithmeticGraph`
- Truth anchor: `D5/S3/Combinatorics/Graph/ArithmeticMaps/PhunphayapNoppakaewPongsriiamPolygonsRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/ArithmeticMaps/PhunphayapNoppakaewPongsriiamPolygonsRefutation.cyclicNext`
- Truth anchor: `D5/S3/Combinatorics/Graph/ArithmeticMaps/PhunphayapNoppakaewPongsriiamPolygonsRefutation.polygons`
- Truth anchor: `D5/S3/Combinatorics/Graph/ArithmeticMaps/PhunphayapNoppakaewPongsriiamPolygonsRefutation.result`
