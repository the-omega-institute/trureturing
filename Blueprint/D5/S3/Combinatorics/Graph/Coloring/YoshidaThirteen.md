# Two structural Ramsey thresholds at thirteen

## Abstract

Two ten-vertex six-edge census graphs have ordinary and target Ramsey numbers thirteen.

**Theorem 1.1 (Checked relabeling of the star).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen.star_census_checked`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen.star_census_checked` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

The vertex map [9, 0, 3, 4, 5, 6, 7, 8, 1, 2] from the star template to the graph encoded by `I?C?G?@w?` passes the graph6 relabeling check. The check verifies bijectivity and the adjacency equivalence over all vertex pairs.

**Theorem 1.2 (An avoiding coloring for the star graph).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen.star_census_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen.star_census_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

The coloring on twelve vertices with red graph `K~~~~~~?????` contains no monochromatic copy of the graph encoded by `I?C?G?@w?`. Red is a clique on vertices 0 through 8. All ten target vertices are incident to edges. The other three host vertices cover all blue edges, so blue cannot contain the four disjoint edges of the target.

**Theorem 1.3 (An avoiding coloring for the two-path graph).**

Lean statement: `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen.paths_census_lower`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen.paths_census_lower` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

The coloring on twelve vertices with red graph `K~~~~~~?????` contains no monochromatic copy of the graph encoded by ``I`????H@_``. Red is a clique on vertices 0 through 8. All ten target vertices are incident to edges. The other three host vertices cover all blue edges, so blue cannot contain the four disjoint edges of the target.

**Theorem 1.4 (Exact thresholds for the star graph).**

$$\operatorname{R}\left(G\right) = 13 \land \operatorname{TR}\left(G\right) = 13$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen.star_census_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

Let G be the graph encoded by `I?C?G?@w?`. It is a four-vertex star with three disjoint edges. Its ordinary Ramsey number is the least positive order forcing a monochromatic copy. Its target Ramsey number is the least positive order forcing a Ramsey chain. The terminal copy on thirteen vertices extends to a chain through the common five-edge link. Restricting the order-twelve avoider to each smaller order rules out ordinary forcing below thirteen.

**Theorem 1.5 (Exact thresholds for the two-path graph).**

$$\operatorname{R}\left(G\right) = 13 \land \operatorname{TR}\left(G\right) = 13$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen.paths_census_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

Let G be the graph encoded by ``I`????H@_``. It consists of two three-vertex paths and two disjoint edges. Its ordinary Ramsey number is the least positive order forcing a monochromatic copy. Its target Ramsey number is the least positive order forcing a Ramsey chain. The terminal copy on thirteen vertices extends to a chain through the common five-edge link. Restricting the order-twelve avoider to each smaller order rules out ordinary forcing below thirteen.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen.paths_census_exact`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen.paths_census_lower`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen.star_census_checked`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen.star_census_exact`
- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen.star_census_lower`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaTargetCensus](YoshidaTargetCensus.md)
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/YoshidaThirteen/Chain](YoshidaThirteen/Chain.md)
