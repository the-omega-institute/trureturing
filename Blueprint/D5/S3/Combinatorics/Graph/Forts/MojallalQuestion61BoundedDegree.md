# Mojallal’s Question 6.1 with bounded degree

## Abstract

Fractional zero forcing minus maximum nullity is unbounded on connected graphs of degree at most seventy.

Question 6.1 asks whether fractional zero forcing minus maximum nullity is unbounded over finite connected simple graphs. Section 5 establishes the disconnected case. The single-apex construction in issue 41847 gives a gap of at least t/3 − 1 on t copies of D, with apex degree 17t. The connector path gives unboundedness with a fixed degree cap of 70.

**Definition 1.1 (Four copies at each connector).**

Lean statement: `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61BoundedDegree.ConnectorPath`

*Formalization.* `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61BoundedDegree.ConnectorPath` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Seyed Ahmad Mojallal (2026). *On two open problems concerning fractional zero forcing*. URL: <https://arxiv.org/abs/2612.08785v1>.

*Commentary.*

Index the connectors by Fin r and join successive indices. At each connector place four disjoint copies of the seventeen-vertex graph D and join the connector to every vertex of its four copies. The only remaining edges are those internal to a copy. The vertex type is the disjoint sum of Fin r and Fin r × Fin 4 × Fin 17. For positive r, each vertex is reachable from the first connector.

**Theorem 1.2 (Pointwise degree bound).**

$$\forall r \in \mathbb{N},\; \forall x \in \operatorname{ConnectorPathVertex}\left(r\right),\; \operatorname{degree}\left(\operatorname{ConnectorPath}\left(r\right), x\right) \le 70$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61BoundedDegree.connectorPath_degree_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Seyed Ahmad Mojallal (2026). *On two open problems concerning fractional zero forcing*. URL: <https://arxiv.org/abs/2612.08785v1>.

*Commentary.*

A connector has sixty-eight neighbors in copies and at most two on the path. Each copy vertex has at most eighteen neighbors by counting its connector and bounding its same-copy neighbors by the number of vertices in D.

**Theorem 1.3 (Fractional zero forcing lower bound).**

$$\forall r \in \mathbb{N},\; \frac{40 \cdot r}{3} \le \operatorname{fractionalZeroForcing}\left(\operatorname{ConnectorPath}\left(r\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61BoundedDegree.connectorPath_fractional_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Seyed Ahmad Mojallal (2026). *On two open problems concerning fractional zero forcing*. URL: <https://arxiv.org/abs/2612.08785v1>.

*Commentary.*

A lifted support stays a fort. Outside vertices in its copy see the original neighbors, the attached connector sees the entire support of size at least two, and every other vertex sees zero. The ten indexed inequalities, including the two root-and-b entries, sum to at least ten. Each vertex is counted at most three times, so nonnegative weights contribute at least ten thirds per copy. Summing over four copies per connector and including the nonnegative connector weights gives the fractional lower bound 40r/3.

**Theorem 1.4 (Maximum real symmetric nullity).**

$$\forall r \in \mathbb{N},\; \operatorname{maxSymNullity}\left(\operatorname{ConnectorPath}\left(r\right)\right) \le 13 \cdot r$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61BoundedDegree.connectorPath_max_nullity_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Seyed Ahmad Mojallal (2026). *On two open problems concerning fractional zero forcing*. URL: <https://arxiv.org/abs/2612.08785v1>.

*Commentary.*

For a real symmetric matrix with arbitrary diagonal and exact off-diagonal edge support, deleting connector rows and columns leaves a principal submatrix with 4r diagonal blocks on D. The seed proof combines two invertible seven-by-seven minors with interior rows. Transposing the first using symmetry makes the lower-left cross block zero. Each block has rank at least fourteen by d_rank_lower. Block rank additivity and submatrix rank monotonicity give full rank at least 56r. Rank–nullity on 69r vertices bounds every admissible nullity by 13r. The adjacency matrix supplies an admissible realization, and the possible nullities are integers between zero and 69r. Their supremum is therefore a maximum.

**Theorem 1.5 (An unbounded gap with a fixed degree bound).**

$$\forall L \in \mathbb{R},\; \exists r \in \mathbb{N},\; 0 < r \land \left(\operatorname{Connected}\left(\operatorname{ConnectorPath}\left(r\right)\right) \land \left(\operatorname{card}\left(\operatorname{ConnectorPathVertex}\left(r\right)\right) = 69 \cdot r \land \left((\forall x \in \operatorname{ConnectorPathVertex}\left(r\right),\; \operatorname{degree}\left(\operatorname{ConnectorPath}\left(r\right), x\right) \le 70) \land L < \operatorname{fractionalZeroForcing}\left(\operatorname{ConnectorPath}\left(r\right)\right) - (\operatorname{maxSymNullity}\left(\operatorname{ConnectorPath}\left(r\right)\right) : \mathbb{R})\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61BoundedDegree.connected_bounded_degree_gap_unbounded` (`✓ std3`). ∎

*Resolves.* `Problems/mojallal-2026-connected-fractional-zero-forcing-gap` (proved) by `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61BoundedDegree.connected_bounded_degree_gap_unbounded`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"mojallal-2026-connected-fractional-zero-forcing-gap","declaration_gid":"D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61BoundedDegree.connected_bounded_degree_gap_unbounded","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Seyed Ahmad Mojallal (2026). *On two open problems concerning fractional zero forcing*. URL: <https://arxiv.org/abs/2612.08785v1>.

*Commentary.*

With nullity cast to the reals before subtraction, the two bounds give a gap of at least r/3, or the vertex count divided by 207. For any real L, choose a natural n greater than three times L and set r to n plus one. The same positive r witnesses connectivity, order, degree and the strict gap.

`D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61LPAttainment.fractionalZeroForcing_attained` identifies the fractional value with the minimum in Equation (2.1). The least degree cap allowing an unbounded gap and the exact values of both parameters on this family remain undetermined here.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61BoundedDegree.ConnectorPath`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61BoundedDegree.connected_bounded_degree_gap_unbounded`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61BoundedDegree.connectorPath_degree_le`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61BoundedDegree.connectorPath_fractional_lower`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61BoundedDegree.connectorPath_max_nullity_upper`
- Truth anchor: `D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61LPAttainment.fractionalZeroForcing_attained`
- Dependency: [D5/S3/Combinatorics/Graph/Forts/MojallalQuestion61Matrix](MojallalQuestion61Matrix.md)
