# Affine cycle separation by even parity probes

## Abstract

A uniform affine cycle law has a zero-or-signed character readout; its separating masks are explicit parity witnesses.

**Theorem 1.1 (Exact affine character moment).**

Lean statement: `D5/S3/Combinatorics/Graph/Incidence/AffineCycleSeparation.affineMoment`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Incidence/AffineCycleSeparation.affineMoment` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Translation by a word on which the character is nontrivial negates the whole sum. For a trivial character the shift's sign survives the uniform average.

**Theorem 1.2 (Three witness families for a differing moment).**

Lean statement: `D5/S3/Combinatorics/Graph/Incidence/AffineCycleSeparation.disagree`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Incidence/AffineCycleSeparation.disagree` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Only one side need be tested in the signed-shift family: if that cut is absent on the other side, this is already a discrepancy.

**Theorem 1.3 (Transpose a pair of edge constraints to vertex parities).**

Lean statement: `D5/S3/Combinatorics/Graph/Incidence/AffineCycleSeparation.witness_iff_parities`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Incidence/AffineCycleSeparation.witness_iff_parities` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In a labeled multigraph a cut has even size exactly when its vertex side meets the odd-degree set evenly. Its comparison-mask pairing is the parity against the boundary of that mask. Loops cancel at both ends.

Written application: for two uniform affine cycle laws on shared edge labels, a least-cost even differing moment is a least-cost unanchored absolute-row probe; break cost ties by size and use the nonzero top coefficient on that support. Fundamental cycles of each opposite graph and one shift mask give separate two-parity cut problems. This is not an executable min-cut or a physical CFC claim.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Incidence/AffineCycleSeparation.affineMoment`
- Truth anchor: `D5/S3/Combinatorics/Graph/Incidence/AffineCycleSeparation.disagree`
- Truth anchor: `D5/S3/Combinatorics/Graph/Incidence/AffineCycleSeparation.witness_iff_parities`
