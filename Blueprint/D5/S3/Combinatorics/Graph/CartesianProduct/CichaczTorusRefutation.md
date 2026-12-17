# A counterexample to the group distance magic criterion

## Abstract

Labeling the Cartesian product of cycles of lengths 3 and 24 in a group of exponent 6 with constant open-neighborhood sums forces two distinct vertices to have equal labels.

**Definition 1.1 (The cycle-length factor).**

$$\forall s \in \mathbb{N},\; \operatorname{cycleFactor}\left(s\right) = \operatorname{if} (\operatorname{mod}\left(s, 4\right) = 0) \operatorname{then} \operatorname{div}\left(s, 4\right) \operatorname{else} \operatorname{if} (\operatorname{mod}\left(s, 4\right) = 2) \operatorname{then} \operatorname{div}\left(s, 2\right) \operatorname{else} s$$

*Formalization.* `D5/S3/Combinatorics/Graph/CartesianProduct/CichaczTorusRefutation.cycleFactor` (`✓ std3`).

*Citation.* Sylwia Cichacz, Paweł Dyrlaga, and Dalibor Froncek (2020). *Group distance magic Cartesian product of two cycles*. DOI: [10.1016/j.disc.2019.111807](https://doi.org/10.1016/j.disc.2019.111807). URL: <https://arxiv.org/abs/1905.04946v1>.

*Commentary.*

Section 3 defines f(s) as s/4 for multiples of four, s/2 for lengths congruent to two modulo four, and s for odd lengths.

**Definition 1.2 (Group distance magic labeling).**

$$\forall m \in \mathbb{N},\; \forall n \in \mathbb{N},\; \forall G \in Type,\; [\operatorname{AddCommGroup}\left(G\right)] \operatorname{hasMagicLabeling}\left(m, n, G\right) \Leftrightarrow (\exists L \in \operatorname{Equiv}\left(\operatorname{Fin}\left(m\right) \times \operatorname{Fin}\left(n\right), G\right),\; \exists c \in G,\; \forall v \in \operatorname{Fin}\left(m\right) \times \operatorname{Fin}\left(n\right),\; \sum_{u \in \operatorname{neighborFinset}\left(\operatorname{boxProd}\left(\operatorname{cycleGraph}\left(m\right), \operatorname{cycleGraph}\left(n\right)\right), v\right)} \operatorname{L}\left(u\right) = c)$$

*Formalization.* `D5/S3/Combinatorics/Graph/CartesianProduct/CichaczTorusRefutation.hasMagicLabeling` (`✓ std3`).

*Citation.* Sylwia Cichacz, Paweł Dyrlaga, and Dalibor Froncek (2020). *Group distance magic Cartesian product of two cycles*. DOI: [10.1016/j.disc.2019.111807](https://doi.org/10.1016/j.disc.2019.111807). URL: <https://arxiv.org/abs/1905.04946v1>.

*Commentary.*

A labeling is a bijection from the product vertex set to the additive group G. The cycle graphs use indices modulo their lengths. The Cartesian product changes one coordinate along an edge and keeps the other fixed. The sum runs over the actual open neighborhood of each vertex and has the same value c at every vertex.

**Definition 1.3 (Conjecture 4.1).**

$$claim \Leftrightarrow (\forall m \in \mathbb{N},\; \forall n \in \mathbb{N},\; 3 \le m \Rightarrow \left(3 \le n \Rightarrow (\forall G \in Type,\; [\operatorname{AddCommGroup}\left(G\right)] [\operatorname{Fintype}\left(G\right)] \operatorname{FintypeCard}\left(G\right) = m \cdot n \Rightarrow \left(\operatorname{Even}\left(m \cdot n\right) \Rightarrow (\forall r \in \mathbb{N},\; \operatorname{exponent}\left(G\right) = r \Rightarrow (\operatorname{hasMagicLabeling}\left(m, n, G\right) \Leftrightarrow (\operatorname{lcm}\left(m, n\right) \le 2 \cdot r \cdot \operatorname{min}\left(\operatorname{cycleFactor}\left(m\right), \operatorname{min}\left(\operatorname{cycleFactor}\left(n\right), \operatorname{gcd}\left(m, n\right)\right)\right))))\right))\right))$$

*Formalization.* `D5/S3/Combinatorics/Graph/CartesianProduct/CichaczTorusRefutation.claim` (`✓ std3`).

*Citation.* Sylwia Cichacz, Paweł Dyrlaga, and Dalibor Froncek (2020). *Group distance magic Cartesian product of two cycles*. DOI: [10.1016/j.disc.2019.111807](https://doi.org/10.1016/j.disc.2019.111807). URL: <https://arxiv.org/abs/1905.04946v1>.

*Commentary.*

The conjecture takes all natural cycle lengths at least three and every finite abelian group G of order mn with mn even. The number r is the exponent of G. The asserted biconditional places existence of a group distance magic labeling on the left and the numerical threshold on the right.

**Theorem 1.4 (The criterion fails for cycles of lengths 3 and 24).**

$$\neg (\forall m \in \mathbb{N},\; \forall n \in \mathbb{N},\; 3 \le m \Rightarrow \left(3 \le n \Rightarrow (\forall G \in Type,\; [\operatorname{AddCommGroup}\left(G\right)] [\operatorname{Fintype}\left(G\right)] \operatorname{FintypeCard}\left(G\right) = m \cdot n \Rightarrow \left(\operatorname{Even}\left(m \cdot n\right) \Rightarrow (\forall r \in \mathbb{N},\; \operatorname{exponent}\left(G\right) = r \Rightarrow (\operatorname{hasMagicLabeling}\left(m, n, G\right) \Leftrightarrow (\operatorname{lcm}\left(m, n\right) \le 2 \cdot r \cdot \operatorname{min}\left(\operatorname{cycleFactor}\left(m\right), \operatorname{min}\left(\operatorname{cycleFactor}\left(n\right), \operatorname{gcd}\left(m, n\right)\right)\right))))\right))\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CartesianProduct/CichaczTorusRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/cichacz-dyrlaga-froncek-2019-torus-distance-magic-conjecture-4-1` (refuted) by `D5/S3/Combinatorics/Graph/CartesianProduct/CichaczTorusRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"cichacz-dyrlaga-froncek-2019-torus-distance-magic-conjecture-4-1","declaration_gid":"D5/S3/Combinatorics/Graph/CartesianProduct/CichaczTorusRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Sylwia Cichacz, Paweł Dyrlaga, and Dalibor Froncek (2020). *Group distance magic Cartesian product of two cycles*. DOI: [10.1016/j.disc.2019.111807](https://doi.org/10.1016/j.disc.2019.111807). URL: <https://arxiv.org/abs/1905.04946v1>.

*Commentary.*

Take m = 3, n = 24 and G = ZMod 6 × ZMod 6 × ZMod 2. The group has order 72 and exponent 6. The three inputs to the minimum are 3, 6 and 3, so the bound is 36 and the least common multiple is 24.

Write L(i,j) for a label and P(i,j) for L(i,j) + L(i+1,j+1). The open neighborhood of (i,j) consists of the two distinct horizontal and two distinct vertical neighbors. Comparing the weights at (i,j+1) and (i−1,j+2) cancels the labels at (i−1,j+1) and (i,j+2). This gives P(i,j) = P(i−2,j+2). Three iterations restore the first coordinate and add six to the second.

Along the diagonal put a(t) = L(t mod 3,t mod 24) and b(t) = a(t) + a(t+1). Then b has period six. Alternating the six adjacent pair sums gives a(t+6) − a(t). Its value is the same in each block of six steps. Adding six such blocks gives zero because six annihilates every group element. Hence a(36) = a(0), although the vertices (0,12) and (0,0) are distinct. This contradicts injectivity for every choice of the common weight.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CartesianProduct/CichaczTorusRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/CartesianProduct/CichaczTorusRefutation.cycleFactor`
- Truth anchor: `D5/S3/Combinatorics/Graph/CartesianProduct/CichaczTorusRefutation.hasMagicLabeling`
- Truth anchor: `D5/S3/Combinatorics/Graph/CartesianProduct/CichaczTorusRefutation.result`
