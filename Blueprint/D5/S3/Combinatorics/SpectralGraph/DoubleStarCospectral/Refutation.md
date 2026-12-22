# Refutation at thirty-four leaves

## Abstract

Refutation at thirty-four leaves

**Theorem 1.1 (Two possible isomorphism forms).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Refutation.normalized_shapes`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Refutation.normalized_shapes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emily Barranca; Michael D. Barrus (2025). *A characterization of all graphs cospectral to the double star P2(1,n)*. URL: <https://arxiv.org/pdf/2506.06934v1#page=10>.

*Commentary.*

Every graph on forty vertices cospectral with the double star must admit either the four-vertex path template with class sizes four, one, one, thirty-four and no isolates, or the five-vertex path with sizes two, one, two, one, thirty-three and one isolated vertex. Reversing a path changes only its labels. The rank and moment conditions reduce to integer constraints on four or five positive class sizes whose sum is at most forty. Exhaustion of these constraints gives the two forms.

**Theorem 1.2 (Equal class sizes give isomorphic graphs).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Refutation.same_shape_iso`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Refutation.same_shape_iso` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emily Barranca; Michael D. Barrus (2025). *A characterization of all graphs cospectral to the double star P2(1,n)*. URL: <https://arxiv.org/pdf/2506.06934v1#page=10>.

*Commentary.*

For two graphs on forty vertices with the same template and equal class sizes, choose a bijection between corresponding vertex fibers. Their union is a bijection preserving and reflecting all adjacency, so the graphs are isomorphic.

**Definition 1.3 (The two-mate conjecture).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Refutation.claim`

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Refutation.claim` (`✓ std3`).

*Citation.* Emily Barranca; Michael D. Barrus (2025). *A characterization of all graphs cospectral to the double star P2(1,n)*. URL: <https://arxiv.org/pdf/2506.06934v1#page=10>.

*Commentary.*

For every natural number k greater than two, there exist two graphs on the vertex set of the double star with four leaves at its first centre and k leaves at its other centre. Each graph is cospectral with that double star, neither is isomorphic to it, and they are not isomorphic to each other.

**Theorem 1.4 (Refutation at thirty-four leaves).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Refutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/barranca-barrus-2025-double-star-two-cospectral-mates` (refuted) by `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"barranca-barrus-2025-double-star-two-cospectral-mates","declaration_gid":"D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Emily Barranca; Michael D. Barrus (2025). *A characterization of all graphs cospectral to the double star P2(1,n)*. URL: <https://arxiv.org/pdf/2506.06934v1#page=10>.

*Commentary.*

Take k equal to thirty-four. The four-path form is isomorphic to the original double star. Any non-original cospectral graph must therefore be of the same remaining five-path form with the specified class sizes. Two graphs of that form are isomorphic. Thus the asserted pair of non-isomorphic non-original graphs cannot exist at this parameter.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Refutation.claim`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Refutation.normalized_shapes`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Refutation.result`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Refutation.same_shape_iso`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Blowup](Blowup.md)
