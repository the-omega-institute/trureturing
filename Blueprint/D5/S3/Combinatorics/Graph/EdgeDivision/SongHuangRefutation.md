# A singleton branch-exchange orbit with a nontrivial EDV fiber

## Abstract

Two trees on seventeen vertices refute the sufficiency in Song–Huang Problem 5.1.

**Definition 1.1 (The quantified published equivalence).**

$$claim \Leftrightarrow (\forall (n : \mathbb{N}), \forall (T : \operatorname{Tree}\left(n\right)), \operatorname{DEDV}\left(T\right) \Leftrightarrow (\forall (U : \operatorname{Tree}\left(n\right)), \operatorname{ReflTransGen}\left(Step, T, U\right) \Rightarrow \operatorname{Same}\left(T, U\right)))$$

*Formalization.* `D5/S3/Combinatorics/Graph/EdgeDivision/SongHuangRefutation.claim` (`✓ std3`).

*Citation.* Rui Song, Qiongxiang Huang (2023). *A Relation on Trees and the Topological Indices Based on Subgraph*. DOI: [10.46793/match.89-2.343S](https://doi.org/10.46793/match.89-2.343S). URL: <https://arxiv.org/abs/2207.03357v1>.

*Commentary.*

Problem 5.1, printed page 364 of the journal article, compares DEDV with the singleton isomorphism orbit under branch exchange. Tree n is a simple graph on Fin n together with its IsTree proof. Same T U means existence of an adjacency-preserving vertex bijection. Fin n supplies labels for all finite trees of order n.

For each unordered edge uv, cut G u v deletes that edge. branch G u v is the vertices reachable from v in the cut graph. branchSize is its cardinality and splitSize is the minimum of the two component orders. edv T i counts actual edges with splitSize equal to i+1, where i ranges over Fin (n/2). DEDV T asserts Same T U for every tree U of the same order with edv U = edv T.

Step T U chooses distinct anchors u,v and arbitrary finite subsets S,R of adjacent branch roots. Each x in S is adjacent to u and its cut component excludes v. Each y in R satisfies the opposite condition. This is exactly exclusion of the neighbor on the unique anchor-to-anchor path. The sums of component vertex counts agree. All edges ux and vy for selected roots are deleted and all vx and uy are inserted, respectively. The output U is a tree on the same vertices. Both empty subsets are allowed and give the identity. Lean's ReflTransGen allows all finite sequences, including zero steps. The prose of Definition 3.1 and Figure 2 fixes the attachment index in the printed equation (1).

**Theorem 1.2 (The seventeen-vertex refutation).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EdgeDivision/SongHuangRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/song-huang-2023-dedv-branch-exchange` (refuted) by `D5/S3/Combinatorics/Graph/EdgeDivision/SongHuangRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"song-huang-2023-dedv-branch-exchange","declaration_gid":"D5/S3/Combinatorics/Graph/EdgeDivision/SongHuangRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Rui Song, Qiongxiang Huang (2023). *A Relation on Trees and the Topological Indices Based on Subgraph*. DOI: [10.46793/match.89-2.343S](https://doi.org/10.46793/match.89-2.343S). URL: <https://arxiv.org/abs/2207.03357v1>.

*Commentary.*

The two trees T and U are given by paths. T has 1-0-2, 1-5-6-7-8, 1-9-10-11, 0-3-4, 2-12-13-14-15, 2-16. U has 0-1-2, 0-3-4-5-6, 0-7-8-9-10, 1-11, 2-12-13-14, 2-15-16. Following decreasing parent labels proves connection to 0, and nonroot vertices index the edges bijectively. The cut masks and their complements are the actual cut components, proved by parent paths and invariance of membership across surviving edges. Their EDVs both equal (5,4,3,2,0,1,0,1). The middle degree-three vertex in U is adjacent to a leaf, whereas no vertex with that property exists in T.

The certificate quantifies over the full powersets of eligible roots for each increasing pair of anchors. The masks agree with actual component cardinalities. All balanced choices are empty or one of twenty listed rows. Each row defines an explicit permutation swapping equal path suffixes, whose action on the full adjacency relation is checked. Reversing the anchors preserves the exchanged edge set. Transporting an arbitrary step through a graph isomorphism preserves eligible sets, branch orders and output adjacency. Induction on ReflTransGen proves that every tree reachable from T is isomorphic to T.

The EDV mate U contradicts DEDV T, so the reverse implication of the full quantified equivalence fails. The proof establishes the singleton orbit for T and the two trees' EDV equality and nonisomorphism. The general family, minimum witness order and global classification are outside the theorem. The earlier equiseparability and plucking polynomial exchange examples are discussed in the source note.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeDivision/SongHuangRefutation.claim`
- Truth anchor: `D5/S3/Combinatorics/Graph/EdgeDivision/SongHuangRefutation.result`
