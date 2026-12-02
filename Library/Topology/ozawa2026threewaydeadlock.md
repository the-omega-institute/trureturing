---
bibkey: ozawa2026threewaydeadlock
authors: Makoto Ozawa
year: 2026
title: Is every knot a three-way deadlock? Counterexamples and a universality conjecture for the segment number
doi:
url: https://arxiv.org/abs/2611.29175v2
claim: Question 10.4 asks for the three-segment crossing number of T(2,2k+1) and whether its ratio to 2k+1 is unbounded. The defect argument below answers the ratio question for the full odd sequence.
strata_touched: []
license: citation-only
triage: anchor
---

# Three-segment crossing numbers of two-strand torus knots

A three-segment diagram is partitioned at three ordinary points into
simple arcs. For each pair of arcs, the same arc is over at all their
crossings. Ozawa asks for the exact minimum \(c_3(T(2,2k+1))\) and
whether \(c_3(T(2,q))/q\) is unbounded.
[Question 10.4](https://arxiv.org/html/2611.29175v2#S10)

## The ratio tends to infinity

Let \(D\) be a three-segment diagram of a nontrivial knot and
\(\gamma\) its underlying plane curve. Average the cowrithe identity
over the eight choices of over-segment for the three segment pairs.
Six choices give descending unknot diagrams and the other two give
the knot and its mirror. The average yields
\[
 a_2(D)=\frac{\delta(\gamma)}2+S,
\]
where \(\delta\) is the plane-curve defect and \(S\) sums the
signed interleaved crossing pairs within single segment pairs.
Empty bigon and half-bigon removals on each pair of simple arcs
give \(-\sum_{i<j}\lfloor c_{ij}/2\rfloor\le S\le0\).
Consequently \(2a_2(D)\le\delta(\gamma)\).
[Hass–Nowik, §4](https://arxiv.org/abs/0708.2509)
· [Douba, Corollary 2.2](https://arxiv.org/abs/1906.06145)

Chang–Erickson's defect bound \(|\delta(\gamma)|=O(N^{3/2})\)
for \(N\) crossings applies to every such diagram. The Conway
skein recurrence gives \(a_2(T(2,2k+1))=k(k+1)/2\), so
\[
 c_3(T(2,q))=\Omega(q^{4/3})\qquad(q\ge3\text{ odd}).
\]
In particular \(c_3(T(2,q))/q\to\infty\) along the full odd
sequence. The exact minimum in the first part of Question 10.4
is open.
[Chang–Erickson, Theorem 5.7](https://arxiv.org/abs/1510.00571v5)
· [Proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1203)

## Upper bound and optimum when two pair counts are minimal

Removing the outer empty monogon in Ozawa's spiral and relocating
its partition point gives \(c_3\le k^2+3k-1\) for every \(k\).
In any diagram with two pair counts equal to \(k\), the crossing
change inequality for knot Floer \(\tau\) makes both classes positive
after choosing chirality. Cutting along their common segment
gives proper arcs in a disk. Their endpoints and the position of
the third partition point force at least \(2I-1\) crossings between
the remaining segments, where \(I\) is the inversion count of the
two classes along the slit. Ozawa's Conway crossing-pair count
gives \(I=k(k+1)/2\). Thus the upper bound is attained as the
minimum within this class.
[Ozawa, §§3 and 8.4](https://arxiv.org/html/2611.29175v2)
· [Ozsváth–Szabó, Corollaries 1.5 and 1.7](https://arxiv.org/abs/math/0301149)
· [Proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1203)
