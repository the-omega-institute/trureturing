# Induced oriented path and cycle irregularity

## Abstract

Induced-copy irregularity for every consistently directed path and cycle of order at least three.

**Theorem 1.1 (Positive and distinct induced-copy degrees).**

$$\forall (n: \mathbb{N}), \forall (h: 3 \leq n), \forall (c: \operatorname{Bool}), \exists (V: \operatorname{Type}), \exists (f: \operatorname{Fintype}\left(V\right)), \exists (G: \operatorname{OrientedGraph}\left(V\right)), 2 \leq \operatorname{Fintype.card}\left(V\right) \land (\forall v: V, 0 < \operatorname{copyDegree}\left(\operatorname{pattern}\left(h, c\right), G, v\right)) \land \operatorname{Function.Injective}\left(\operatorname{copyDegree}\left(\operatorname{pattern}\left(h, c\right), G\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/InducedExactness/DovzhenokOrientedIrregularity.exists_irregular_host` (`✓ std3`). ∎

*Resolves.* `Problems/dovzhenok-et-al-2026-induced-oriented-path-cycle-irregularity` (proved) by `D5/S3/Combinatorics/Graph/InducedExactness/DovzhenokOrientedIrregularity.exists_irregular_host`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"dovzhenok-et-al-2026-induced-oriented-path-cycle-irregularity","declaration_gid":"D5/S3/Combinatorics/Graph/InducedExactness/DovzhenokOrientedIrregularity.exists_irregular_host","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Tatiana Dovzhenok; Ilya Lukashenko; Andrei Mikhalev; Yahor Filiuta (2026). *On infinite families of [P_n]-irregular graphs*. DOI: [10.48550/arXiv.2609.24707](https://doi.org/10.48550/arXiv.2609.24707). URL: <https://arxiv.org/abs/2609.24707v1>.

*Commentary.*

Section 7, page 20 of arXiv:2609.24707v1 poses the existence problem for induced irregular oriented graphs for directed paths and directed cycles, both of order at least three. The Boolean is fixed before the existential host is chosen. The finite instance f supplies both the host order and the finiteness of the degree counts.

Use independent layers with forward arcs selected by Boolean matrices. For the cyclic host add every last-to-first arc. A copy traverses all layers exactly once. A valid transversal selects one vertex per layer and has all required forward arcs. The correspondence preserves every arc and nonarc and is bijective on vertex sets, and restricts to a bijection at an incident vertex. The incident count is the product of the numbers of valid prefixes and suffixes.

For orders three, four and five, the layer widths are (3,6,5), (3,6,5,1), and (2,2,2,3,2), respectively. Finite certificates verify the entire degree table and distinctness for each choice of pattern.

For n = k + 5 with k at least one, use width two and transitions U,L,U repeated k times,L,L, where U has rows (1,1),(0,1) and L is its transpose. The middle degrees at offset i from zero through k are 9(k-i)+3 and 9i+6. The eight exterior degrees are 3k plus 1,2,4,5 and 6k plus 4,5,7,8. Distinct residues separate the middle progressions from each other and the exterior values, and the exterior groups are separated by 3k-1. All degrees are positive. The construction has 2n vertices in this range.

Dovzhenok, Lukashenko and Filiuta, arXiv:2512.05487v2, Theorem 6, already settle directed triangles, because their ordinary copies are induced in simple oriented hosts. Theorem 3 treats ordinary directed quadrangles and Theorem 7 ordinary directed cycles of every order. Longer cycles can have chords. The transversal correspondence accounts for induced copies in these hosts. The paper's broader conjecture concerns infinite families for connected undirected patterns.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/InducedExactness/DovzhenokOrientedIrregularity.exists_irregular_host`
- Dependency: [D5/S3/Combinatorics/Graph/InducedExactness/LayeredOrientedIncidence](LayeredOrientedIncidence.md)
