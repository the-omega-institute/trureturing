# Cut parity and four-color labels

## Abstract

Cut parity forces distinct direct and attachment colors and gives a three-label rule at cubic vertices.

**Theorem 1.1 (Degree sums and cuts).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.sum_degrees`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.sum_degrees` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

For a finite loopless edge set, sum the degrees over a subset of vertices. An internal edge contributes twice and a crossing edge contributes once. If every vertex in the subset has even degree, the cut has even size.

**Theorem 1.2 (A common color at a two-edge cut).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.attachment_colors_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.attachment_colors_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

In a loopless graph satisfying the color parity laws, each color meets the cut in an even number of edges. If the cut is exactly the set of the two attachments, they must have the same color.

**Theorem 1.3 (Parity in the attachment color).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.even_internal_attachment_color`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.even_internal_attachment_color` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

Assume the color parity laws and that the cut is exactly the set of the two attachments, which have the same color. Every other color has even internal edge count. An even total internal edge count therefore forces the attachment color to have even internal edge count as well.

**Theorem 1.4 (Closing the attachment side).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.closure_cut_and_internal`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.closure_cut_and_internal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

Suppose the cut consists of two distinct attachments. An edge subset contains both attachments and the direct edge joining their outside endpoints. If both outside endpoints have degree at most two in that subset, adjoining them closes the cut in the subset and increases its internal edge count by exactly three.

**Theorem 1.5 (Distinct direct and attachment colors).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.direct_color_ne_attachment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.direct_color_ne_attachment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

Assume the graph is loopless, satisfies the color parity laws, and has a cut of two distinct attachments with even total internal edge count. Suppose the direct edge joins their outside endpoints in the graph and each endpoint has degree at most two in the common attachment color. If the direct edge had that color, adjoining both endpoints would close the cut in that color and add exactly three internal edges to its even count, contradicting the color parity law.

**Theorem 1.6 (Three nonzero labels at a cubic vertex).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.cubic_xor`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.cubic_xor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

Represent the four colors by two bits. Take three pairs, each with distinct colors, and assume each color occurs an even number of times among the six entries. The three pairwise bitwise sums are nonzero and sum to zero, so they are pairwise distinct.

**Theorem 1.7 (The edge coloring from a decomposition).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.coloringParity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.coloringParity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

In a colored even cycle decomposition with palette Fin 4, give each graph edge the color of the unique cycle that contains it. The resulting color classes have even degrees and have even internal edge count on each set with no crossing edge of that color.

**Theorem 1.8 (Degree bound in each color).**

Lean statement: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.degree_le_two`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.degree_le_two` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Alex Diko; Ján Mazák (2026). *Even cycle decompositions of small regular graphs*. URL: <https://arxiv.org/abs/2611.41240v1>.

*Commentary.*

The induced edge coloring of a colored even cycle decomposition with palette Fin 4 has at most two edges of any one color incident with a vertex.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.attachment_colors_eq`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.closure_cut_and_internal`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.coloringParity`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.cubic_xor`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.degree_le_two`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.direct_color_ne_attachment`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.even_internal_attachment_color`
- Truth anchor: `D5/S3/Combinatorics/Graph/EvenCycleDecomposition/ColorParity.sum_degrees`
- Dependency: [D5/S3/Combinatorics/Graph/EvenCycleDecomposition/CycleColoring](CycleColoring.md)
