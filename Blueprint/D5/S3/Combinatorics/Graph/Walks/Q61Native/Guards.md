# Literal matrices and one-edge certificates for two below-angle returns

## Abstract

Literal quadratic matrices and attained one-edge guards for native returns.

The game is due to Meyerovitch and Young; the construction is Lemma 213.1 at Theory revision f7793740bb84fe42c7b0242c5f57b55d00445f38. Rows are Bob source states and columns are destinations. Y permutes both indices. All eleven Alice edges have duration one, and all forty-five preparation costs are retained. Each one-edge certificate proves a lower bound for all nine competitors and supplies an attaining predecessor for each destination. Q61Native/Returns composes these certificates and proves the closed interval identities and physical suffix residual.

**Theorem 1.1 (The exact fixture lies inside the strict chamber).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Guards.fixture_chamber`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Native/Guards.fixture_chamber` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Put s = sqrt(2), t = 1/4 + 2s/15, r = 1/5, b = 1/2 + s/5, v = 1/25 and ell = 1/3. Write d = t−r, e = b−v, c = 3b−2, h = 1−d−e, W = c+h, cut = ell+h and top = ell+W. All twenty-three strict inequalities in the expanded chamber hold. The proof bounds the positive root between 7/5 and 10/7.

**Theorem 1.2 (Eleven physical Alice edges).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Guards.edge_count`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Native/Guards.edge_count` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Four critical edges, four critical preparations, the forced return, loop and identity preparation give exactly eleven edges.

**Theorem 1.3 (Literal physical lengths of the five native words).**

Lean statement: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Guards.physical_lengths`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Walks/Q61Native/Guards.physical_lengths` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

I and S each have two edges, P and M each have ten, and E = IP has twelve. Each critical-return bracket contributes two physical edges.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Guards.edge_count`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Guards.fixture_chamber`
- Truth anchor: `D5/S3/Combinatorics/Graph/Walks/Q61Native/Guards.physical_lengths`
- Dependency: [D5/S3/Combinatorics/Graph/Walks/Q61EndpointEnvelope](../Q61EndpointEnvelope.md)
