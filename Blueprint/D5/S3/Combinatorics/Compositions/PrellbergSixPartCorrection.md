# Correction chains for six positive parts

## Abstract

Disjoint correction chains reserve the divisor-three contribution in the five-cut rank census.

**Definition 1.1 (Correction chains and their ranks).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergSixPartCorrection.correctionChains`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergSixPartCorrection.correctionChains` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For n≥9 and gcd(n,6)=3, let a=n−6. The five weak cuts are nondecreasing integers in [0,a], and their rank is their sum. For each integer s from zero through floor(a/3), the correction chain has n+1 vertices, with successive ranks from 3s through 3s+n.

At n=9 the chains start at (0,0,0,0,0) and (0,0,1,1,1). Their incremented coordinates, numbered from zero, are 434343222 and 104321043 respectively. For larger admissible totals start at (0,0,s,s,s). Raise the fifth cut to a, the fourth cut to a, the second cut to s, and the first cut to s. Keep the first n+1 vertices of this 2a+1 vertex path. Its third cut remains s, so different anchors give disjoint chains.

**Definition 1.2 (Separate the Gaussian rank census).**

Lean statement: `D5/S3/Combinatorics/Compositions/PrellbergSixPartCorrection.correctionPartition`

*Formalization.* `D5/S3/Combinatorics/Compositions/PrellbergSixPartCorrection.correctionPartition` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Thomas Prellberg (2026). *A positivity conjecture of Prellberg and Stanton*. DOI: [10.48550/arXiv.2610.26878](https://doi.org/10.48550/arXiv.2610.26878). URL: <https://arxiv.org/abs/2610.26878v1>.

*Commentary.*

The chains and the cuts outside their image partition the rectangle. The Gaussian polynomial for the rectangle counts every cut by rank. The correction sums q^(3s+j) over the anchors s and offsets 0≤j≤n. Its anchor factor is the divisor-three term in Prellberg’s equation (2). The complementary sum counts the remaining cuts by rank.

## References

- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergSixPartCorrection.correctionChains`
- Truth anchor: `D5/S3/Combinatorics/Compositions/PrellbergSixPartCorrection.correctionPartition`
- Dependency: [D5/S3/Combinatorics/Compositions/PrellbergSevenPart](PrellbergSevenPart.md)
