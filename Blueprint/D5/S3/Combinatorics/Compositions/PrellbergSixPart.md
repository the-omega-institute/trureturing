# Prellberg’s Gaussian quotient for six-part compositions

## Abstract

The rank-packet statistic for six ordered positive parts when the total has gcd three with six.

**Definition 1.1 (The exponent on each composition).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergSixPart.statistic`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergSixPart.statistic` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Let n≥9 with gcd(n,6)=3 and put C=n+1. Replace the first five partial sums by their values minus their positions. The five weak cuts have rank equal to their sum. A vertex on the correction chain starting at rank 3s receives exponent 3s+6j at offset j.

The residual cuts form maximal fifth-cut runs. `D5/S3/Combinatorics/Compositions/PrellbergSixPartRuns.runVertices` labels each run by its first cut tuple. Within each residue class modulo six, pair the starts and exclusive ends by rank, breaking ties by the lexicographic order of the labels. At each rank, send the active source labels to the active labels of the re-paired runs in lexicographic order.

Split each re-paired run into six-vertex packets. A vertex at offset j in a packet based at rank b receives exponent b+Cj. The rule uses the active labels of the whole rank, so successive ranks in a packet can come from different rows and can include non-cover steps.

**Theorem 1.2 (The generating polynomial and its Gaussian quotient).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergSixPart.composition_identity`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Compositions/PrellbergSixPart.composition_identity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Thomas Prellberg (2026). *A positivity conjecture of Prellberg and Stanton*. DOI: [10.48550/arXiv.2610.26878](https://doi.org/10.48550/arXiv.2610.26878). URL: <https://arxiv.org/abs/2610.26878v1>.

*Commentary.*

For every n≥9 with gcd(n,6)=3, write S(r,d) for the sum of q^(jd) over 0≤j<r and G for the Gaussian binomial with top n−1 and bottom 5. Let A be the Gaussian binomial with top n/3−1 and bottom 1 evaluated at q³. With C=n+1, there is a coefficientwise nonnegative integer polynomial H such that G=A S(C,1)+H S(6,1). The polynomial P summing q to the statistic over all ordered positive six-part compositions of n is A S(C,6)+H S(6,C).

The nonnegative quotient in `D5/S3/Combinatorics/Compositions/PrellbergSixPartPositivity.residual_quotient_positive` guarantees endpoint balance. The rank-preserving transport in `D5/S3/Combinatorics/Compositions/PrellbergRankPackets.packetEquiv_rank` gives the original rank census using the actual packet bases. Cancellation of S(6,1), whose constant term is one, identifies that base census with H.

The theorem gives S(6,1)P=G S(6,C), so P is the defining quotient R_(n,6) in Prellberg's paper. In equation (2), three is the only nontrivial divisor of the gcd and its Möbius value is −1, so A is the paper's correction. Theorem 2 proves positivity of H in this domain, and equation (3) gives the polynomial decomposition. The rule above realizes the generating identity requested by Problem 2 in §5 on this gcd-three six-part domain.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergRankPackets.packetEquiv_rank`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergSixPart.composition_identity`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergSixPart.statistic`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergSixPartPositivity.residual_quotient_positive`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergSixPartRuns.runVertices`
- Dependency: [D5/S3/Combinatorics/Compositions/PrellbergSixPartPositivity](PrellbergSixPartPositivity.md)
