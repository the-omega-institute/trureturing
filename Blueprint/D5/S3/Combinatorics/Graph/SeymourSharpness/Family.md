# Exact Seymour-distance sharpness for every parameter

## Abstract

Exact Seymour-distance sharpness for every parameter

Theorem 1.2 of the cited paper gives the sharpness construction developed in its Section 3. The stated theorem gives the lower distance bound; its block V_r supplies exact attainment. The reusable SeymourSharpness library supplies the dependent composition, modular circulants, block construction and neighborhood calculations. These two conclusions combine its minimum-root characterization and walk bounds, then reindex the actual relation to Fin n. The result formalizes known mathematics and does not prove the proposed universal upper bound for arbitrary oriented graphs.

**Theorem 1.1 (Every minimum root has exact distance r).**

Lean statement: `D5/S3/Combinatorics/Graph/SeymourSharpness/Family.family_sharpness`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SeymourSharpness/Family.family_sharpness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Arpan Sadhukhan; Sagnik Sen (2026). *Locating a Seymour vertex in oriented graphs having minimum outdegree at most 7*. URL: <https://arxiv.org/abs/2606.30588v2>.

*Commentary.*

Exactly the q vertices of block zero have minimum outdegree delta. For 1<=i<=r, the degree is the integer part of (delta-i)/2 plus delta-i, which exceeds delta. The final two blocks have degrees r+2delta+1 and delta+q. Blocks before r have exact second degree one less than first degree, while block r is Seymour. Each arc stays in its block or advances one block. Projection bounds all walks shorter than r, and successive complete cross edges construct a length-r walk from each minimum root to block r. The dependent finite carrier is nonempty for q positive.

**Theorem 1.2 (The finite-carrier existence theorem).**

Lean statement: `D5/S3/Combinatorics/Graph/SeymourSharpness/Family.exists_sharpness`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/SeymourSharpness/Family.exists_sharpness` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Arpan Sadhukhan; Sagnik Sen (2026). *Locating a Seymour vertex in oriented graphs having minimum outdegree at most 7*. URL: <https://arxiv.org/abs/2606.30588v2>.

*Commentary.*

For every positive q and every natural r, there exist n and one asymmetric relation on Fin n whose minimum outdegree is 3r+2, which has exactly q minimum roots, and in which every minimum root has a length-r walk to a Seymour endpoint and every walk to every Seymour endpoint has length at least r. The finite reindexing transports the relation, both neighborhood cardinalities, and directed walks. The selected positive-r statement follows directly. The proof also covers r=0 without an additional hypothesis.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/SeymourSharpness/Family.exists_sharpness`
- Truth anchor: `D5/S3/Combinatorics/Graph/SeymourSharpness/Family.family_sharpness`
