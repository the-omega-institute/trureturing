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

On a fixed base the active magnitudes must be among the $n$ consecutive
base labels, so $n\ge s$ is also necessary. Partition the first $4s$ offsets
into four consecutive blocks. For $s=2m$ their lengths are
$(2m+1,2m-1,2m,2m)$, and for $s=2m+1$ they are
$(2m+1,2m+1,2m+2,2m)$. Within each block, pair the first and last
offsets, then the second and penultimate offsets, and so on. This leaves
the midpoints of the first two blocks, whose difference is $s$. Pair these
as well. The odd blocks provide the even gaps and the even blocks
provide the odd gaps. The midpoint pair supplies the second occurrence
of the largest gap, so each gap from $1$ through $s$ occurs twice.

For the two pairs $(a,a+k)$ and $(b,b+k)$ of gap $k$, use the cyclic
row $(a,b,a+k,b+k)$. Its weights are $(k,-k,-k,k)$ and the
positive and negative offset sums both equal $a+b+k$. For each
additional square append $(t+3,t+1,t+4,t+2)$, starting at $t=4s$ and
increasing $t$ by four. Each added row balances at magnitude one.
Adding $n$ to the offsets preserves the balance. The active magnitudes
are precisely $1$ through $s$, so the construction works on every
eligible base of order at least $s$.

With $s$ triangles, the $3s$ labels would have to split into $s$ balanced
triples. In each triple the singleton sign side equals the sum of the
other two labels. The full label sum therefore equals twice the sum of
$s$ distinct selected labels. Even twice the sum of the largest $s$
labels falls short by at least $s(s+1)/2$ since $n\ge s$.

## Falsifier

A square ornament with $p<s$ or $n<s$, a fixed eligible base with
$p,n\ge s$ on which the displayed rows fail, or an ornament of $s$
triangles with $s$ attachment vertices contradicts the result.

## Evidence

The Lean theorem is
`D5.S3.Combinatorics.EdgeLabeling.DDMOGSquareDiagonal.square_ornaments_and_diagonal`.
At $s=p=n=2$, the one-based rows $(5,7,6,8)$ and $(1,2,3,4)$ balance
at magnitudes one and two, respectively. On the edgeless base with
labels $1$ and $2$, they give eight internal arcs and eight cross arcs,
and every joined vertex has weight zero.
[Lean proof](../D5/S3/Combinatorics/EdgeLabeling/DDMOGSquareDiagonal.lean)

## Triage

### What the settlement shows

For each $s\ge1$, the minimum cycle count at length four is $s$.
On every specified finite oriented DDM base of order $n$, an unshifted
ornament of $p$ squares at $s$ distinct attachment vertices exists if and
only if $p\ge s$ and $n\ge s$. For $p=s$, the minimum common length is
four and is attained on every eligible base of order at least $s$.

## ASSUMED-UNVERIFIED

Priority beyond the sources and search scope cited in issue #40418 is
unverified.
