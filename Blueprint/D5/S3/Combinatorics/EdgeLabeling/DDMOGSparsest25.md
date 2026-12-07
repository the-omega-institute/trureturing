# Minimum arc count of a connected DDMOG at order 25

## Abstract

The minimum arc count of a connected DDMOG on twenty-five vertices is 38.

**Theorem 1.1 (The connected minimum at order 25 is 38).**

$$\operatorname{IsLeast}\left(\{m : Nat | \exists D \in \operatorname{Digraph}\left(\operatorname{Fin}\left(25\right)\right),\; \exists f \in \operatorname{Fin}\left(25\right) \to Int,\; \operatorname{Asymm}\left(\operatorname{Adj}\left(D\right)\right) \land \left(\operatorname{Connected}\left(\operatorname{U}\left(D\right)\right) \land \left(\operatorname{IsDDMLabeling}\left(D, f\right) \land \operatorname{edgeCount}\left(D\right) = m\right)\right)\}, 38\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest25.connectedArcCounts25_isLeast` (`✓ std3`). ∎

*Resolves.* `Problems/aceska-lort-ripperger-wilcher-ddmog-order-25` (proved) by `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest25.connectedArcCounts25_isLeast`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"aceska-lort-ripperger-wilcher-ddmog-order-25","declaration_gid":"D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest25.connectedArcCounts25_isLeast","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

Question 1.15 of Aceska, Lort, Ripperger and Wilcher asks for the connected minimum at each order and when it differs from MS(n). Theorem 1.14 and Table 2 give MS(25) = 38 for DDMOGs with no isolated vertices. The connected minimum agrees with that value.

The underlying graph U(D) is Digraph.toSimpleGraphInclusive. Asymmetry excludes loops and opposite arcs. The labels are the integers 1 through 25, each used once. The weight is the incoming label sum minus the outgoing label sum. Connectedness gives positive degree at every vertex, so the degree-sum bound gives 75 at most twice the arc count. An integer arc count is therefore at least 38.

Label index i by i + 1 for i from 0 through 24. Use these arcs in index coordinates.

(0,22), (1,8), (1,15), (2,4), (2,9), (3,0), (3,9), (4,17), (5,19), (6,12), (6,13), (7,5), (7,14), (8,23), (9,6), (10,3), (10,17), (11,5), (11,12), (12,18), (13,23), (14,2), (14,4), (15,19), (16,6), (16,13), (17,15), (18,0), (18,11), (19,21), (20,7), (20,16), (21,8), (21,10), (22,24), (23,22), (24,1), (24,20).

The pairs are distinct and have no loops or opposite arcs. The incoming and outgoing sums both equal 23, 25, 15, 11, 18, 20, 27, 21, 24, 7, 22, 19, 19, 24, 8, 20, 21, 16, 13, 22, 25, 20, 25, 23, 23 in index order. Starting at index 0, each underlying edge below reaches a new vertex.

(0,3), (0,18), (0,22), (3,9), (3,10), (18,11), (18,12), (22,23), (22,24), (9,2), (9,6), (10,17), (10,21), (11,5), (23,8), (23,13), (24,1), (24,20), (2,4), (2,14), (6,16), (17,15), (21,19), (5,7). These 24 edges reach all 25 vertices. The certificate gives feasibility at 38, and the degree-sum bound gives leastness.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest25.connectedArcCounts25_isLeast`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGSparsest24](DDMOGSparsest24.md)
