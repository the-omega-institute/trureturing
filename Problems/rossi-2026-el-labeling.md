---
slug: rossi-2026-el-labeling
bibkey: rossi2026permutohedron
doi: 10.48550/arXiv.2611.25741
url: https://arxiv.org/abs/2611.25741v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Geometry/Permutohedra/OrderedPartitions
  - D5/S3/Combinatorics/Geometry/Permutohedra/FaceLattice
---

# Rossi’s inversion-prescribed EL-labeling

## Problem

Giovanni Rossi states Conjecture 8.7 in *Beyond geometric lattices: pseudo-atoms
and redundant join representations in the face lattice of the permutohedron*.

> For every \(n\ge 2\) the lattice \(L_n\) has an EL-labelling with labels
> \(0,1,\ldots,\binom n2\), in which the atom \(\rho\) receives the label
> \(\operatorname{inv}(\rho)\) on the edge from \(\bot\).

Here \(L_n\) is the type-A permutohedron face lattice with the empty face as
bottom. The label of a cover is independent of the interval in which the
cover appears. In every closed interval the increasing maximal chain must
be unique and its label word strictly lexicographically smaller than each
competing word. The conjecture expressly includes \(n=2\). The word
“increasing” admits strict and weak readings.
[Conjecture 8.7](https://arxiv.org/html/2611.25741v1#S8.Thmtheorem7) · [Definitions in §8.1](https://arxiv.org/html/2611.25741v1#S8.SS1)

## Motivation

The inversion count fixes the labels out of the bottom, but leaves labels
on adjacent block merges undetermined. A single function on covers must
satisfy all intervals at once while keeping the same finite label range.

## Gap

Theorem 8.2 gives recursive atom orderings and Corollary 8.3 gives
CL-shellability. Section 8.4 reports satisfiability searches for
\(n=3,4,5\). These results leave the all-orders edge-labeling with the prescribed
integer values to be established. Sagan and Sundaram separately ask for an
EL-labeling of the divisible ordered-partition poset in Question 2.8.
[Rossi, §8](https://arxiv.org/html/2611.25741v1#S8) · [Sagan–Sundaram, §2](https://arxiv.org/pdf/2506.23355v3) · [Preregistration #45949](https://github.com/the-omega-institute/trureturing/issues/45949)

## Route

Write \(N=\binom n2\) and let \(r\) be the rank of the source face of a merge.
A cut is bad if an element of the left block exceeds an element of the
right block. Label a bad cut by \(r\) plus the number of bad cuts strictly
to its right. Label a good cut by \(N\) minus the number of good cuts
strictly to its right. Both counts use all present cuts. In an interval,
delete the rightmost available bad cut, or the leftmost available good cut
once no available bad cut remains. Locality of cut status forces these
choices in any strictly rising chain.

For an interval from bottom to a nonempty face, start with the blockwise
increasing atom of the target, which uniquely minimizes the initial inversion count. Any
feasible first merge above this atom increases the label. The interval from bottom to
itself has the singleton chain with an empty label word. A different atom
has an available descent, and a rising suffix from that atom would start
with a label below its bottom-edge label. For the weak convention subtract
the source rank on merge edges and keep the inversion labels on bottom
edges. Every merge increases rank by one, and the first merge from an
atom starts at rank zero.

## Falsifier

For the proposed labeling, an out-of-range label, a wrong bottom label,
an interval with zero or several rising maximal chains, or a competing
word weakly below the proposed rising word would falsify the claimed
construction. Refuting the conjecture itself would require an order
\(n\ge 2\) for which all cover labelings with the specified range and
bottom labels fail.

## Evidence

The frozen declaration
`D5/S3/Combinatorics/Geometry/Permutohedra/RossiAllIntervals.rossi_conjecture_8_7`
gives two label functions on covers with values in
\(\operatorname{Fin}(\binom n2+1)\). Both take the prescribed values on
bottom edges. In every comparable interval the same saturated chain is
uniquely strictly rising for the first and uniquely weakly rising for the
second, and each of its words is strictly lexicographically first.
`RossiAllIntervals.intervalMaxChain_iff` identifies these saturated chains
with the maximal chains in the source definition. The native models
identify nonempty faces with ordered partitions and reverse inclusion of
cumulative cuts. Its compiled axiom closure is `propext`,
`Classical.choice` and `Quot.sound`.

## Triage

`theorem`. Conjecture 8.7 is a named first-tier question from the
preprint.

### What the settlement shows

The construction uses only the inversion count, the rank of a merge
source, and the good and bad cuts to the right of the deleted cut.
Both conventions take values in the paper's prescribed range and select the same
chain for every interval, including the empty word at equal endpoints.
This provides the all-orders EL-labeling asked for in §8.4. The scope is
Rossi's type-A lattice and the prescribed inversion labels. Those bottom
labels force the entire alphabet. Inserting the largest entry into a
permutation of size \(n-1\) adds any number of inversions from zero through
\(n-1\). Induction therefore realizes every prescribed label on a bottom
edge.

## ASSUMED-UNVERIFIED

Priority beyond the bounded arXiv, Crossref and repository searches is
unverified. The exact proof is repository-derived. The primary edition
attests the conjecture and the prior results above.
[Existing literature note](../Library/FiniteGeometry/rossi2026permutohedron.md)
