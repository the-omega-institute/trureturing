# Connected well-hued graphs with prescribed first gap

## Abstract

Connected well-hued graphs realize every first gap in the range asked for by Boyer, Kuenzel, Lyle and Pellico.

**Theorem 1.1 (Existence for every prescribed first gap).**

$$\forall a \in Nat,\; \forall j \in Nat,\; 4 \le j \Rightarrow \left(j + 2 \le a \Rightarrow \left(\exists V \in Type,\; \exists F \in \operatorname{Fintype}\left(V\right),\; \exists G \in \operatorname{SimpleGraph}\left(V\right),\; \exists order \in Nat \to Nat,\; \operatorname{card}\left(V, F\right) = 2 \cdot a \land \left(\operatorname{Connected}\left(G\right) \land \left(order\left(1\right) = a \land \left(order\left(2\right) = a + j \land \left(\forall k \in Nat,\; 1 \le k \Rightarrow \left(\left(\exists S \in \operatorname{Finset}\left(V\right),\; \operatorname{Maximal}\left((\lambda T: \operatorname{Finset}\left(V\right) \mapsto \operatorname{Colorable}\left(\operatorname{induce}\left(G, (T: \operatorname{Set}\left(V\right))\right), k\right)), S\right)\right) \land \left(\forall S \in \operatorname{Finset}\left(V\right),\; \operatorname{Maximal}\left((\lambda T: \operatorname{Finset}\left(V\right) \mapsto \operatorname{Colorable}\left(\operatorname{induce}\left(G, (T: \operatorname{Set}\left(V\right))\right), k\right)), S\right) \Rightarrow \operatorname{card}\left(S\right) = order\left(k\right)\right)\right)\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Products/BoyerWellHuedFirstGap.result` (`✓ std3`). ∎

*Resolves.* `Problems/boyer-kuenzel-lyle-pellico-2025-well-hued-first-gap` (proved) by `D5/S3/Combinatorics/Graph/Products/BoyerWellHuedFirstGap.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"boyer-kuenzel-lyle-pellico-2025-well-hued-first-gap","declaration_gid":"D5/S3/Combinatorics/Graph/Products/BoyerWellHuedFirstGap.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Geoffrey Boyer, Kirsti Kuenzel, Jeremy Lyle, Ryan Pellico (2025). *Well-hued graphs with first difference two*. DOI: [10.48550/arXiv.2506.04993](https://doi.org/10.48550/arXiv.2506.04993). URL: <https://arxiv.org/abs/2506.04993v1>.

*Acknowledgement.* Wayne Goddard, Kirsti Kuenzel, Eileen Melville (2022). *Well-hued graphs*. DOI: [10.1016/j.dam.2022.06.010](https://doi.org/10.1016/j.dam.2022.06.010). URL: <https://people.computing.clemson.edu/~goddard/papers/wellhued.pdf>.

*Commentary.*

This answers the existence question at the end of Section 5 of arXiv:2506.04993v1. The natural numbers a and j stand for the independence number and the first gap. The inequality j + 2 <= a expresses the upper bound in the question without truncated subtraction. F is the finite vertex enumeration. The induced graph uses the set underlying the finset, and Maximal uses the inclusion order on vertex finsets. A maximal set exists for each positive k.

Set m = a - j + 2 and r = j - 2. Attach r pendant vertices to a distinguished vertex of the m-clique, then give every base vertex a private leaf. Each vertex reaches the distinguished vertex, and the m + r = a base vertices and their leaves give order 2a. The rules for maximal independent sets and pendant extensions in coronas are stated by Goddard, Kuenzel and Melville, Section 3.2 of Well-hued graphs, DOI 10.1016/j.dam.2022.06.010. The result applies those rules directly to this particular base graph.

At k = 1 an independent set contains at most one member of each private-leaf pair. If it misses a pair, its private leaf can be inserted, so maximality gives exactly a vertices. At k >= 2 a chosen set is colorable exactly when it contains at most k clique vertices. Inject the chosen clique vertices into the k colors, give each base pendant a color different from the distinguished vertex, and then give each private leaf a color different from its base vertex. This constructs a fresh coloring on each chosen set.

Maximality therefore forces every nonclique vertex and exactly min(k,m) clique vertices. The common order for k >= 2 is a + r + min(k,m), giving a + j at k = 2. The family of colorable vertex sets is finite and contains the empty set, so it has a maximal member.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Products/BoyerWellHuedFirstGap.result`
