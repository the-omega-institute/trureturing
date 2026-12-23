# Ramsey numbers of the graph ``G`?GOK``

## Abstract

The six-edge census graph ``G`?GOK`` has ordinary and target Ramsey numbers eleven.

**Theorem 1.1 (Exact forcing orders for ``G`?GOK``).**

$$\operatorname{R}\left(G\right) = 11 \land \operatorname{TR}\left(G\right) = 11$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target50.exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Naoki Yoshida (2026). *Target Ramsey Numbers: Smallest Counterexamples and Two-Row Ladders*. DOI: [10.48550/arXiv.2612.02508](https://doi.org/10.48550/arXiv.2612.02508). URL: <https://arxiv.org/html/2612.02508v2#S1>.

*Commentary.*

The certificate uses the label ``G?`@`_``. A checked vertex permutation identifies that graph with the census graph ``G`?GOK``.

Normalize the first eight vertices up to vertex relabeling and color exchange using the 6,178 catalog representatives. Each branch extends its host by one vertex. A checked chain covers the incident masks that agree with its occupied edges, and the checker certifies that every incident mask is covered. A chain on a smaller host lifts through the remaining vertex inclusions.

The ten-vertex coloring with red graph `I~~~w????` excludes an ordinary monochromatic copy in either color. Restricting this coloring gives the lower bound at every smaller positive order.

Certificate source https://github.com/the-omega-institute/trureturing/issues/43919#issuecomment-7676037028

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Coloring/YoshidaEleven/Census/EightVertices/Target50.exact`
