# No coefficientwise greatest tree for sufficiently large order

## Abstract

Above an explicit order threshold, every tree with a fixed number of leaves admits a competitor with more connected zero forcing sets at some cardinality.

**Definition 1.1 (The coefficient comparison).**

$$\forall p, n \in \mathbb{N}, 5 \le p \land p \cdot \operatorname{choose}\left(p, 2\right) + 1 \le n \Rightarrow \forall T \in \operatorname{Trees}\left(n, p\right), \exists U \in \operatorname{Trees}\left(n, p\right), \exists i \in \mathbb{N}, \operatorname{z}\left(T, i\right) < \operatorname{z}\left(U, i\right)$$

*Formalization.* `D5/S3/Combinatorics/Graph/ZeroForcing/GreatestTreeObstruction.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Sanjay Mukherjee; Papi Ray (2026). *On the connected zero forcing polynomial of finite trees*. URL: <https://arxiv.org/html/2611.10985v2#S6.Thmtheorem1>.

*Commentary.*

Mukherjee and Ray ask this question in the first sentence of Conjecture 6.1 on printed page 24 of arXiv:2611.10985v2. The later qualitative clause on the growth of incomparable maximal elements remains open.

For each natural number p at least five and order n at least p times choose(p, 2) plus one, every finite simple tree T on n vertices with p degree-one vertices has a finite simple tree U on n vertices with p degree-one vertices and a natural number i such that U has strictly more connected zero forcing sets of size i than T. Trees(n, p) represents this class of finite graphs. The function z gives the connected zero forcing coefficient.

**Theorem 1.2 (Two witnesses exclude a greatest tree).**

$$\forall p, n \in \mathbb{N}, 5 \le p \land p \cdot \operatorname{choose}\left(p, 2\right) + 1 \le n \Rightarrow \forall T \in \operatorname{Trees}\left(n, p\right), \exists U \in \operatorname{Trees}\left(n, p\right), \exists i \in \mathbb{N}, \operatorname{z}\left(T, i\right) < \operatorname{z}\left(U, i\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/ZeroForcing/GreatestTreeObstruction.result` (`✓ std3`). ∎

*Resolves.* `Problems/mukherjee-ray-greatest-tree` (proved) by `D5/S3/Combinatorics/Graph/ZeroForcing/GreatestTreeObstruction.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mukherjee-ray-greatest-tree","declaration_gid":"D5/S3/Combinatorics/Graph/ZeroForcing/GreatestTreeObstruction.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Sanjay Mukherjee; Papi Ray (2026). *On the connected zero forcing polynomial of finite trees*. URL: <https://arxiv.org/html/2611.10985v2#S6.Thmtheorem1>.

*Commentary.*

Every connected zero forcing set contains the subtree spanned by the branching vertices. The components outside this subtree are pendant paths, one per leaf. A connected set containing the subtree takes a prefix of each path. If there are at least two branching vertices, the product of the prefix counts has sum of factors at most n plus p minus two.

A positive integer product is maximized by balanced factors. Starting with a maximizing tuple at sum n plus p minus two, increment a smallest factor to build the balanced spider's tuple of prefix counts. The union bound for two empty prefixes gives a strictly smaller loss than the gain from this increment under the stated threshold. The spider therefore exceeds every tree with multiple branching vertices in the total number of connected zero forcing sets and at some coefficient.

A tree with exactly one branching vertex is a spider. By Brimkov's spider formula its degree-p coefficient is p. For a tree with two adjacent centers carrying two and p minus two legs, the degree-p sets contain both centers and the first vertices of all legs except one at each center. The resulting coefficient 2 times (p minus two) is strictly larger than p.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/GreatestTreeObstruction.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/ZeroForcing/GreatestTreeObstruction.result`
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/ConnectedForcingCrossingRefutation](ConnectedForcingCrossingRefutation.md)
- Dependency: [D5/S3/Combinatorics/Graph/ZeroForcing/SpiderAndDoubleCenter](SpiderAndDoubleCenter.md)
