---
slug: li-2020-fixed-length-composition-mode
bibkey: li2020asymptoticmultinomial
doi: null
url: https://cs.uwaterloo.ca/journals/JIS/VOL23/Li/li14.html
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Compositions/HeinzA323111
---

# Li's fixed-length composition mode

## Problem

Let A(n, q) be the number of ordered lists of n positive integers summing to 2n with largest part q. The explicit c = 1 mode-location clause asks whether there is a positive integer q equal to the floor of the binary logarithm of n or to its successor such that A(n, r) ≤ A(n, q) for every positive integer r. The published abstract takes n > 2, and the body of Conjecture 4 says “any n.” The proof uses n = 3, which lies in both ranges. The separate weak-unimodality clause allows ties. The explicit c = 1 formula gives the two indices unambiguously even though the general-c sentence in the body repeats the successor. [Published abstract, Definition 1 and Conjecture 4](https://cs.uwaterloo.ca/journals/JIS/VOL23/Li/li14.pdf)

## Motivation

Heinz A323111 studies ordered positive compositions of the same total 2n, counted by the difference between their largest and smallest parts. Li asks for a mode of the largest part when the length is fixed at n. [Heinz A323111 formalization](../D5/S3/Combinatorics/Compositions/HeinzA323111.lean)

## Gap

The two proposed positions must be compared against every positive candidate maximum for each n in the stated range. One count strictly larger than both proposed counts at the same n refutes the clause.

## Route

Let B(l, s, q) count length-l compositions of total s with every part at most q. At length zero the count is one for total zero and zero otherwise. At a positive length, the first part ranges from 1 to min(s, q). Removing it gives a bijection on each first-part class with the tail compositions at the same cap and reduced total. This yields a recurrence on length and total. For q > 0 the difference of the counts at caps q and q − 1 counts exactly the compositions with largest part q.

## Falsifier

At n = 3, A(3, 1) = 0, A(3, 2) = 1 and A(3, 3) = 6. The floor of the binary logarithm is 1, so both proposed indices fail the maximum inequality when compared with the count at 3.

## Evidence

The Lean source uses the capped-count recurrence and proves the negation of the universal mode-location clause for n > 2. [Formal statement and proof](../D5/S3/Combinatorics/Partitions/LiCompositionModeRefutation.lean)

R. H. Hardin's 2010 OEIS table A180281, whose first revision credits a formula to Robert Gerbicz, already gives the counts (1, 6, 3) for n = 3 and maximum box occupancies 1, 2, 3. Adding one to each of the n ordered occupancies gives n positive parts of sum 2n and raises the maximum by one. Hence the table gives A(3, 2) = 1, A(3, 3) = 6 and A(3, 4) = 3. A(3, 1) is zero since three parts of size at most one cannot sum to six. The archived counts were public by August 2010. [OEIS data and attribution](../Library/Asymptotics/hardin2010a180281.md)

### References

- Jiyou Li, “Asymptotic Estimate for the Multinomial Coefficients,” *Journal of Integer Sequences* **23** (2020), Article 20.1.3, abstract and Conjecture 4, p. 3. Published online December 28, 2019. [Journal record](https://cs.uwaterloo.ca/journals/JIS/VOL23/Li/li14.html)
- Jiyou Li, “Asymptotic estimate for the polynomial coefficients,” arXiv:1405.1803v4, December 3, 2014, Conjectures 1.4 and 4.1, pp. 3 and 7. [Version 4](https://arxiv.org/abs/1405.1803v4) · [Preprint DOI](https://doi.org/10.48550/arXiv.1405.1803)
- R. H. Hardin, with a formula credited to Robert Gerbicz, “Triangle read by rows: T(n,k) = number of arrangements of n indistinguishable balls in n boxes with the maximum number of balls in any box equal to k,” *The On-Line Encyclopedia of Integer Sequences*, A180281. Entry credited August 24, 2010. Revision 1 dated August 27, 2010. [Entry](https://oeis.org/A180281) · [Revision history](https://oeis.org/history?seq=A180281&start=40)

## Triage

### What the settlement shows

The universal mode-location assertion fails at n = 3 because the count at the third position exceeds both proposed counts. The weak-unimodality clause and the sufficiently-large-n mode claims in the earlier preprints remain unresolved by this finite counterexample.

## ASSUMED-UNVERIFIED

Priority for an explicit refutation remains unresolved.
