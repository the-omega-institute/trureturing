---
bibkey: alexeevmixon2025forbiddensidon
authors: Boris Alexeev; Dustin G. Mixon
year: 2025
title: "Forbidden Sidon subsets of perfect difference sets, featuring a human-assisted proof"
doi: 10.48550/arXiv.2510.19804
url: https://arxiv.org/abs/2510.19804v2
claim: "Theorem 8 excludes the marks 1, 2, 4, 8 at prime orders. Section 3 gives an order-eight example. Section 8 asks for the smallest size of a forbidden Sidon set. Construction 15 gives a cubic recurrence for perfect difference sets."
strata_touched:
  - D5/S3/Combinatorics/CyclicDifferenceSets/DoublingChain
  - D5/S3/Combinatorics/CyclicDifferenceSets/OrderCriterion
  - D5/S3/Combinatorics/CyclicDifferenceSets/UnitExistence
  - D5/S3/Geometry/FiniteGeometry/AlexeevMixonConstruction15
license: citation-only
triage: anchor
---

# Forbidden Sidon subsets of perfect difference sets

## Verified locator

Boris Alexeev and Dustin G. Mixon, arXiv:2510.19804v2, DOI
[10.48550/arXiv.2510.19804](https://doi.org/10.48550/arXiv.2510.19804).
The versioned PDF gives the definition of perfect difference sets in Definition 5 (p. 2),
the direct proof of Theorem 8 and the order-eight Remark in §3 (pp. 5–6),
the Hall–Baer argument in §5, and the minimum-size question in §8 (p. 13).
[Version 2 abstract](https://arxiv.org/abs/2510.19804v2) · [Version 2 PDF](https://arxiv.org/pdf/2510.19804v2)

The order-eight example is the cyclic perfect difference set
{1, 2, 4, 8, 16, 32, 64, 55, 37} modulo 73. The paper gives a
five-point forbidden Sidon set and asks for the minimum size. Sawin
shows that every three-point integer Sidon set extends, giving the
lower bound four. [Triple extension](https://mathoverflow.net/a/501999)

In §4, Construction 15 (p. 7) starts the recurrence at 0, 0, 1 over
GF(q), with coefficients a₁, a₂, a₃ on the three preceding terms in
order of decreasing index. For some triples the zero indices are periodic
modulo q² + q + 1 and give a perfect difference set. The paragraph after
Construction 15 says that the successful triples can be classified.
Alexeev and Mixon credit Hall's 1938 paper through his 1947 paper.
[Construction 15, p. 7](https://arxiv.org/pdf/2510.19804v2#page=7)

## Related results

Gordon’s *The Prime Power Conjecture is True for n < 2,000,000*, Theorem 2,
states the first multiplier theorem for planar abelian difference sets.
At even order it gives the affine relation for multiplier 2. The doubling
counts in the formal proof also identify the exceptional fiber used in the
odd-order obstruction. [Gordon, Theorem 2](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v1i1r6/pdf)

Baumert and Gordon’s *On the existence of cyclic difference sets with small
parameters*, Theorem 3.1, equation (5), gives the uncentered projection
second moment and credits Baumert’s *Cyclic Difference Sets*, Lemma 3.8.
The centered Cauchy–Schwarz discrepancy bound and the prime support
cutoffs are used to find a unit in the doubling-invariant translate.
Theorem 5.1 also records the Evans–Mann obstruction from equal differences
of numerical multipliers. At order sixteen the formal proof uses two
collisions of differences of doubling iterates.
[Baumert–Gordon, Theorems 3.1 and 5.1](https://arxiv.org/pdf/math/0304502v1)

Will Sawin’s trace-zero argument for all sufficiently large powers of
two concerns classical Singer sets. It appears in his comment under
David E. Speyer’s answer. [Sawin’s comment](https://mathoverflow.net/questions/501983#comment1310978_503157)
