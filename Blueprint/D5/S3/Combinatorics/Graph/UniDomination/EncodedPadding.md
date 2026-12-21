# The adjacency-word padding reduction

## Abstract

The adjacency-word padding reduction.

**Theorem 1.1 (padWord_correct).**

Lean statement: `D5/S3/Combinatorics/Graph/UniDomination/EncodedPadding.padWord_correct`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/UniDomination/EncodedPadding.padWord_correct` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Wayne Goddard, Ortrud R. Oellermann, Peter J. Slater, Henda C. Swart (2000). *Bounds on the Total Redundance and Efficiency of a Graph*. URL: <https://combinatorialpress.com/article/ars/Volume%20054/volume-54-paper-10.pdf>.

*Commentary.*

Adjoining a polarity graph and isolated vertices increases the packing weight by exactly the increase in the integer cutoff. Malformed source words become the empty word, which the graph decoder rejects.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/UniDomination/EncodedPadding.padWord_correct`
