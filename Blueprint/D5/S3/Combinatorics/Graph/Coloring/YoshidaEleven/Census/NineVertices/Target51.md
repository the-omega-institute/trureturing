# Ramsey numbers of the graph `H???Gr_`

## Abstract

The six-edge census graph `H???Gr_` has ordinary and target Ramsey numbers eleven.

**Theorem 1.1 (Exact forcing orders for `H???Gr_`).**

$$\operatorname{R}\left(G\right) = 11 \land \operatorname{TR}\left(G\right) = 11$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target51.exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

The certificate uses the label `H??CB?[`. A checked vertex permutation identifies that graph with the census graph `H???Gr_`.

Normalize the first eight vertices up to vertex relabeling and color exchange using the 6,178 catalog representatives. Each branch extends its host by one vertex. A checked chain covers the incident masks that agree with its occupied edges, and the checker certifies that every incident mask is covered. The three extension levels have 256, 512, and 1,024 masks per prefix, giving 829,197,123,584 full extensions across the fixed catalog. There are 2,503 checked chain patterns on nine vertices, 115 on ten, and 8 on eleven. A chain on a smaller host lifts through the remaining vertex inclusions.

The ten-vertex coloring with red graph `I~~~~{???` has vertex classes of sizes eight and two, with red edges exactly within the class of size eight. Checking the capacities and edge colors of every assignment to these classes excludes an ordinary monochromatic copy in either color. Restricting the coloring gives the lower bound at every smaller positive order.

The two least positive forcing orders also equal eleven under the certificate label. Restricting any larger host to eleven vertices and including the resulting chain proves target forcing at every order at least eleven for both labels.

Certificate source https://github.com/the-omega-institute/trureturing/issues/43919#issuecomment-7676037028

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/NineVertices/Target51.exact`
