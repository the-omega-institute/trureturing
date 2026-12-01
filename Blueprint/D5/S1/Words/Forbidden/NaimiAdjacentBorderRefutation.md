# Two insufficient border conditions

## Abstract

One four-pattern cycle refutes both proposed sufficient conditions.

**Definition 1.1 (Proposed sufficient conditions).**

Lean statement: `D5/S1/Words/Forbidden/NaimiAdjacentBorderRefutation.claim`

*Formalization.* `D5/S1/Words/Forbidden/NaimiAdjacentBorderRefutation.claim` (`✓ std3`).

*Citation.* Ramin Naimi (2026). *Swapping Compatible Words*. DOI: [10.48550/arXiv.2610.31967](https://doi.org/10.48550/arXiv.2610.31967). URL: <https://arxiv.org/html/2610.31967v2#S8.p1>.

*Commentary.*

Section 8 asks about two universal criteria for cycling occurrences of distinct patterns of the same positive length. The first requires each adjacent pair to be compatible in both directions. The second requires equal self-border sets and a common directed border set along the forward edges.

**Theorem 1.2 (A conflict at one shared coordinate).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/Forbidden/NaimiAdjacentBorderRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ramin Naimi (2026). *Swapping Compatible Words*. DOI: [10.48550/arXiv.2610.31967](https://doi.org/10.48550/arXiv.2610.31967). URL: <https://arxiv.org/html/2610.31967v2#S8.p1>.

*Commentary.*

Use the cycle 01, 34, 12, 56 on the alphabet 0 through 6. Each self-border set is {0, 2}, and every adjacent directed border set is {0} in either direction, including the closing edge.

The exact record of 012 is 01 at start 0 and 12 at start 1. The required 34 at start 0 and 56 at start 1 force 4 and 5 at the same output coordinate 1. Thus both universal criteria fail on this cycle.

## References

- Truth anchor: `D5/S1/Words/Forbidden/NaimiAdjacentBorderRefutation.claim`
- Truth anchor: `D5/S1/Words/Forbidden/NaimiAdjacentBorderRefutation.result`
- Dependency: [D5/S1/Words/Forbidden/NaimiDirectedOverlap](NaimiDirectedOverlap.md)
