---
slug: aceska-lort-ripperger-wilcher-square-diagonal
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGSquareDiagonal.square_ornaments_and_diagonal
---

# Square ornaments and the equal-count minimum

## Problem

Questions 1.9 and 1.10 of Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher
in *Questions of minimality for DDMOGs and cycle ornaments*, arXiv:2611.10196v1, ask

> Given integers $L\geq 3$ and $s\geq 1$, what is the minimal $p$ such that $p\overrightarrow{C_L}$ is an $s$-node ornament?

> Given positive integers $p$ and $s$, what is the minimal value of $L$ such that $p\overrightarrow{C_L}$ is an $s$-node ornament?

Fix $L=4$ in Question 1.9 and $p=s$ in Question 1.10. A base of order $n$ is
finite and oriented with a specified consecutive DDM labeling. The $p$
disjoint directed cycles use the labels $n+1$ through $n+pL$. Their unshifted
weighted sum with the base is oriented and DDM and has exactly $s$ distinct
base vertices incident to cross arcs.
[Definition 1.4](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4) ·
[Definition 1.5](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5) ·
[Question 1.9](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem9) ·
[Question 1.10](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10) ·
[Issue #40418](https://github.com/the-omega-institute/trureturing/issues/40418)

## Motivation

The two cases ask how the number of balanced weight classes constrains the
number and length of cycles in an ornament.

## Gap

The fixed-attachment constructions in the preprint include four and six
attachment vertices. These two parameter slices ask for arbitrary positive
attachment counts.

## Route

Opposite vertices of a directed square have opposite internal weights.
At an active magnitude the two sign sides have equal label sums and equal
counts. Positivity and distinctness of the labels imply that each active
class uses at least four vertices. Thus $s$ such classes require $p\ge s$.

For $1\le i\le s$, set $j=2s+1-i$ and use the cyclic row
$(i,i+2s,j,j+2s)$. Its weights are $(a,-a,-a,a)$ for $a=j-i$.
Each sign side sums to $4s+1$ in offsets. The four columns cover disjoint
intervals in $1$ through $4s$, and the magnitudes are $1,3,\ldots,2s-1$.
Append a row $(t+1,t+3,t+2,t+4)$ for each additional square, beginning at
$t=4s$ and increasing $t$ by four. Each added row balances at magnitude
one. Adding $n$ to the offsets preserves the balance and works on every
base of order at least $2s-1$.

With $s$ triangles, the $3s$ labels would have to split into $s$ balanced
triples. In each triple the singleton sign side equals the sum of the
other two labels. The full label sum therefore equals twice the sum of
$s$ distinct selected labels. Even twice the sum of the largest $s$
labels falls short by at least $s(s+1)/2$ since $n\ge s$.

## Falsifier

A square ornament with $p<s$, a labeled oriented DDM base of order at
least $2s-1$ on which the displayed rows fail, or an ornament of $s$
triangles with $s$ attachment vertices contradicts the result.

## Evidence

The Lean theorem is
`D5.S3.Combinatorics.EdgeLabeling.DDMOGSquareDiagonal.square_ornaments_and_diagonal`.
At $s=p=7$ on the edgeless base of order $13$, the construction has $28$
internal and $28$ cross arcs. Its seven attachment labels are $1,3,5,7,9,11,13$,
and every joined vertex has weight zero.
[Lean proof](../D5/S3/Combinatorics/EdgeLabeling/DDMOGSquareDiagonal.lean)

## Triage

### What the settlement shows

For each $s\ge1$, the minimum cycle count at length four is $s$.
For $p=s$, the minimum common length is four.

## ASSUMED-UNVERIFIED

Priority beyond the sources and search scope cited in issue #40418 is
unverified.
