# Exact spectral constraints

## Abstract

Exact spectral constraints

**Theorem 1.1 (Trace reduction to the weighted quotient).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Blowup.trace_pow_quotient`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Blowup.trace_pow_quotient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emily Barranca; Michael D. Barrus (2025). *A characterization of all graphs cospectral to the double star P2(1,n)*. URL: <https://arxiv.org/pdf/2506.06934v1#page=10>.

*Commentary.*

For each positive power, the real adjacency trace of a finite blow-up equals that of its six-class quotient matrix weighted by vertex class sizes. Factor the adjacency matrix through the class indicators and commute the rectangular factors around the trace.

**Theorem 1.2 (Fourth spectral moment of the templates).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Blowup.quotient_trace_four`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Blowup.quotient_trace_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emily Barranca; Michael D. Barrus (2025). *A characterization of all graphs cospectral to the double star P2(1,n)*. URL: <https://arxiv.org/pdf/2506.06934v1#page=10>.

*Commentary.*

For each of the four templates the trace of the fourth quotient power equals twice the square of the edge mass minus four times the minor mass. For a five-vertex path the minor mass is the product of the second and fourth weights times the sum of the three products of pairs of the first, third and fifth weights.

**Theorem 1.3 (Cospectral graphs are template blow-ups).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Blowup.representation_of_cospectral`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Blowup.representation_of_cospectral` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emily Barranca; Michael D. Barrus (2025). *A characterization of all graphs cospectral to the double star P2(1,n)*. URL: <https://arxiv.org/pdf/2506.06934v1#page=10>.

*Commentary.*

Every graph on forty vertices cospectral with the four-leaf and thirty-four-leaf double star is represented by a blow-up of one of the four templates. All active classes occur and other vertices can only be isolated.

**Theorem 1.4 (Exact spectral constraints).**

Lean statement: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Blowup.mass_invariants`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Blowup.mass_invariants` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Emily Barranca; Michael D. Barrus (2025). *A characterization of all graphs cospectral to the double star P2(1,n)*. URL: <https://arxiv.org/pdf/2506.06934v1#page=10>.

*Commentary.*

Every such cospectral blow-up has edge mass thirty-nine and minor mass one hundred thirty-six, from traces seventy-eight and two thousand four hundred ninety-eight at powers two and four.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Blowup.mass_invariants`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Blowup.quotient_trace_four`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Blowup.representation_of_cospectral`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/Blowup.trace_pow_quotient`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/DoubleStarCospectral/RankTwo](RankTwo.md)
