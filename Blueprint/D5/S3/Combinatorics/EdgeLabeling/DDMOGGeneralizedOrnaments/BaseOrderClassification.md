# Base orders for generalized DDMOG ornaments with zero internal arcs

## Abstract

All base orders admitting a generalized ornament with zero internal arcs.

**Theorem 1.1 (Exact base orders with zero internal ornament arcs).**

$$\forall s,k: Nat, 3 \le s \to 4 \le k \to (\operatorname{ZeroBaseOrders}\left(s, k\right) = \operatorname{Ici}\left(\operatorname{L}\left(s, k\right)\right) \land \operatorname{EdgelessZeroBaseOrders}\left(s, k\right) = \operatorname{Ici}\left(\operatorname{L}\left(s, k\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/EdgeLabeling/DDMOGGeneralizedOrnaments/BaseOrderClassification.zero_base_orders_classification` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Roza Aceska; McKailyn Lort; Allison Ripperger; Zach Wilcher (2026). *Questions of minimality for DDMOGs and cycle ornaments*. DOI: [10.48550/arXiv.2611.10196](https://doi.org/10.48550/arXiv.2611.10196). URL: <https://arxiv.org/abs/2611.10196v1>.

*Commentary.*

In the generalized attachment model of Definition 4.1 and equation (7), the join preserves the given consecutively labeled DDM base and gives the ornament the next k labels. A site is a base vertex incident to at least one cross arc. ZeroBaseOrders(s,k) gives the feasible base orders with exactly s sites and no internal ornament arcs. EdgelessZeroBaseOrders(s,k) also requires the base to have no arcs.

For s at least three and k at least four, both sets are upper intervals with the same endpoint L(s,k). The endpoint is s + 1 for k equal to four or five and s congruent to one or two modulo four. In every other case it is s.

There must be at least s base vertices. The four-high minima give the lower bound for k = 4 and supply the four-column constructions. For k = 5 in the exceptional residues, full attachment forces n = s at least five. Each site has a balanced row of five signs in {-1,0,1}. At n = 5 a nonzero total sign forces the weighted row sum to have that sign, and increasing n preserves it. The finite check at n = 5 also shows that every nonzero row of weight zero uses the second column. Its balanced signed sum of all base labels would make s(s + 1)/2 even, which is impossible in those residues.

For six high vertices take A = (1,-1,0,0,-1,1), B = (0,0,1,-1,-1,1), and C = A - B. At five sites use the rows A, -B, C, -A, B in increasing base-label order. At six sites use B, A, C, -B, -A, B. Repeating the four rows A, -A, -A, A preserves the zero column sums weighted by consecutive base labels and adds four sites.

Every witness row has zero signed count and zero signed offset sum. Appending isolated base vertices leaves the column sums unchanged and shifts all high labels by a common amount, preserving every row balance. Additional high vertices can be isolated too.

## References

- Truth anchor: `D5/S3/Combinatorics/EdgeLabeling/DDMOGGeneralizedOrnaments/BaseOrderClassification.zero_base_orders_classification`
- Dependency: [D5/S3/Combinatorics/EdgeLabeling/DDMOGGeneralizedOrnaments](../DDMOGGeneralizedOrnaments.md)
