# Directed rainbow paths at degree five

## Abstract

Every nonempty finite loopless five-in, five-out digraph properly coloured with five colours contains a directed rainbow path of four arcs.

**Definition 1.1 (A path on the original carriers).**

$$\forall (V: Type), \forall (C: Type), \forall (A: \mathrm{Set}\left(V \times V\right)), \forall (c: (A \to C)), (\mathrm{DirectedRainbowPathFour}\left(A, c\right) \iff \exists (p: (\mathrm{Fin}\left(5\right) \to V)), (\mathrm{Injective}\left(p\right) \land \exists (e: (\mathrm{Fin}\left(4\right) \to A)), (\forall (i: \mathrm{Fin}\left(4\right)), (\mathrm{val}\left(e\left(i\right)\right) = (p\left(\mathrm{castSucc}\left(i\right)\right), p\left(\mathrm{succ}\left(i\right)\right))) \land \mathrm{Injective}\left(c \circ e\right))))$$

*Formalization.* `D5/S3/Combinatorics/Graph/Rainbow/DegreeFive.DirectedRainbowPathFour` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Peiru Kuang, Yan Wang (2026). *Graham’s rearrangement conjecture in finite groups*. URL: <https://arxiv.org/abs/2612.02209v1>.

*Commentary.*

The value of the edge at index i is the ordered pair of vertices at i and i+1. Injectivity of p means that all five vertices are distinct. Injectivity of c composed with e means that the four colours are distinct.

**Theorem 1.2 (Four saturated centres suffice).**

$$\forall (V: Type), \forall (R: (V \to (V \to (\mathbb{N} \to Prop)))), \forall (v: (\mathbb{N} \to V)), ((((((\mathrm{Proper}\left(R\right) \land \mathrm{DistinctCore}\left(v\right)) \land \mathrm{Saturated}\left(R, v\right)) \land R\left(v\left(0\right), v\left(1\right), 1\right)) \land R\left(v\left(1\right), v\left(2\right), 2\right)) \land R\left(v\left(2\right), v\left(3\right), 3\right)) \implies \mathrm{RainbowFour}\left(R\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Rainbow/DegreeFive.saturated_centres_force_rainbow_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peiru Kuang, Yan Wang (2026). *Graham’s rearrangement conjecture in finite groups*. URL: <https://arxiv.org/abs/2612.02209v1>.

*Commentary.*

The relation R is loopless, assigns at most one colour to an ordered pair, and has at most one arc of each colour in each star. DistinctCore requires four distinct vertices with indices 0 to 3. Saturated requires every colour from 1 to 5 in both stars at those vertices. If no four-arc rainbow path exists, the centre table satisfies the endpoint test. Assign each missing incidence slot its actual exterior endpoint to obtain a legal completion. Table and merge-tree soundness then supply the path.

**Theorem 1.3 (The arbitrary-host result).**

$$\forall (V: Type), \forall (C: Type), [\mathrm{Finite}\left(V\right)] [\mathrm{Nonempty}\left(V\right)] [\mathrm{Fintype}\left(C\right)] \forall (A: \mathrm{Set}\left(V \times V\right)), \forall (c: (A \to C)), (((((\mathrm{card}\left(C\right) = 5) \land \mathrm{Loopless}\left(A\right)) \land (\forall (v: V), \forall (k: C), \exists! (u: V), \mathrm{HasArc}\left(A, c, u, v, k\right))) \land (\forall (u: V), \forall (k: C), \exists! (v: V), \mathrm{HasArc}\left(A, c, u, v, k\right))) \implies \mathrm{DirectedRainbowPathFour}\left(A, c\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Rainbow/DegreeFive.degree_five_rainbow_path` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peiru Kuang, Yan Wang (2026). *Graham’s rearrangement conjecture in finite groups*. URL: <https://arxiv.org/abs/2612.02209v1>.

*Commentary.*

Here HasArc is witnessed by an actual member of A with the specified endpoints and colour. Loopless requires different endpoints for every member of A. Opposite arcs can coexist. The number of unused colours exceeds the number of earlier vertices at each of the first three greedy extensions. Relabel those colours and apply the saturated-centre theorem.

**Theorem 1.4 (Properness and degree give the per-colour stars).**

$$\forall (V: Type), \forall (C: Type), [\mathrm{Finite}\left(V\right)] [\mathrm{Fintype}\left(C\right)] \forall (G: \mathrm{Digraph}\left(V\right)), \forall (c: (\mathrm{arcCarrier}\left(G\right) \to C)), ((\mathrm{card}\left(C\right) = 5) \implies (\mathrm{PaperStars}\left(G, c\right) \iff ((\forall (v: V), \forall (k: C), \exists! (u: V), \mathrm{HasArc}\left(\mathrm{arcCarrier}\left(G\right), c, u, v, k\right)) \land (\forall (u: V), \forall (k: C), \exists! (v: V), \mathrm{HasArc}\left(\mathrm{arcCarrier}\left(G\right), c, u, v, k\right)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Rainbow/DegreeFive.paper_stars_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Peiru Kuang, Yan Wang (2026). *Graham’s rearrangement conjecture in finite groups*. URL: <https://arxiv.org/abs/2612.02209v1>.

*Commentary.*

For any finite vertex type, arcCarrier G is the ordered adjacency relation of the Mathlib digraph G. PaperStars requires all incoming and outgoing neighbour types to have cardinality five and their induced colour maps to be injective. The equivalence uses the bijectivity of each star map onto the five-element palette.

**Theorem 1.5 (Kuang and Wang, Problem 1.3 at degree five).**

$$\forall (V: Type), \forall (C: Type), [\mathrm{Finite}\left(V\right)] [\mathrm{Nonempty}\left(V\right)] [\mathrm{Fintype}\left(C\right)] \forall (G: \mathrm{Digraph}\left(V\right)), \forall (c: (\mathrm{arcCarrier}\left(G\right) \to C)), ((((\mathrm{card}\left(C\right) = 5) \land \mathrm{Loopless}\left(G\right)) \land \mathrm{PaperStars}\left(G, c\right)) \implies \mathrm{DirectedRainbowPathFour}\left(\mathrm{arcCarrier}\left(G\right), c\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Rainbow/DegreeFive.kuang_wang_problem_1_3_degree_five` (`✓ std3`). ∎

*Resolves.* `Problems/kuang-wang-2026-problem-1-3-degree-five` (proved) by `D5/S3/Combinatorics/Graph/Rainbow/DegreeFive.kuang_wang_problem_1_3_degree_five`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"kuang-wang-2026-problem-1-3-degree-five","declaration_gid":"D5/S3/Combinatorics/Graph/Rainbow/DegreeFive.kuang_wang_problem_1_3_degree_five","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Peiru Kuang, Yan Wang (2026). *Graham’s rearrangement conjecture in finite groups*. URL: <https://arxiv.org/abs/2612.02209v1>.

*Commentary.*

The loopless Mathlib digraph has arbitrary finite nonempty vertex type. The degree-five hypotheses are exactly PaperStars with the original colour map. This gives Bucić et al.'s Problem 1.6 at degree five. The arbitrary-host question for degrees at least six remains open.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Rainbow/DegreeFive.DirectedRainbowPathFour`
- Truth anchor: `D5/S3/Combinatorics/Graph/Rainbow/DegreeFive.degree_five_rainbow_path`
- Truth anchor: `D5/S3/Combinatorics/Graph/Rainbow/DegreeFive.kuang_wang_problem_1_3_degree_five`
- Truth anchor: `D5/S3/Combinatorics/Graph/Rainbow/DegreeFive.paper_stars_iff`
- Truth anchor: `D5/S3/Combinatorics/Graph/Rainbow/DegreeFive.saturated_centres_force_rainbow_four`
- Dependency: [D5/S3/Combinatorics/Graph/Rainbow/DegreeFiveChecker](DegreeFiveChecker.md)
