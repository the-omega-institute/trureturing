---
slug: aceska-lort-ripperger-wilcher-five-node-two-cycles
bibkey: aceskalortrippergerwilcher2026minimality
doi: 10.48550/arXiv.2611.10196
url: https://arxiv.org/abs/2611.10196v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeTwoCycles.twoCycles_fiveNode_minimum
---

# Minimum length for two directed cycles with five attachment nodes

## Problem

Question 1.10 of Roza Aceska, McKailyn Lort, Allison Ripperger and Zach Wilcher
in *Questions of minimality for DDMOGs and cycle ornaments* asks

> Given positive integers $p$ and $s$, what is the minimal value of $L$ such that $p\overrightarrow{C_L}$ is an $s$-node ornament?

Take $p=2$ and $s=5$. A length $L\ge 3$ is feasible if there exists a finite
oriented base of order $n$ with a specified consecutive difference distance magic
(DDM) labeling by $1,\ldots,n$ and a bijective labeling of the two disjoint
directed cycles by $n+1,\ldots,n+2L$. The cycles are disjoint from the base.
The admissible join is the weighted sum at shift zero. It retains the
original arcs and labelings, is oriented, has a combined DDM labeling,
and has exactly five distinct base vertices incident to cross arcs.
[Definition 1.4](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem4) ·
[Definition 1.5](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem5) ·
[Question 1.10](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem10)

## Motivation

The minimum measures how many vertices two directed cycles need to balance
the label sums at five distinct attachment nodes.

## Gap

Theorem 1.6 and Table 1 give a construction with four cycles and five
attachment nodes for $7\le L\le n+3$. The two-cycle, five-attachment slice
requires a separate lower bound and an attaining labeling.
[Theorem 1.6](https://arxiv.org/html/2611.10196v1#S1.Thmtheorem6) ·
[Issue #40331](https://github.com/the-omega-institute/trureturing/issues/40331)

## Route

The internal cycle weight is the predecessor label minus the successor
label. It is nonzero because $L\ge 3$ and the labeling is injective. At weight
$k>0$ the cycle vertex sends a cross arc to base label $k$. At weight $-k$
it receives one from base label $k$. At each of the five magnitudes the
positive and negative label sums must agree, since the base was already
DDM. Conversely, these balance conditions and the bounds on the magnitudes
give the required oriented DDM join by the weighted-sum correspondence.
Five distinct magnitudes in $1,\ldots,n$ force $n\ge 5$.

Both sign sides in each magnitude class are nonempty by positivity.
Distinct labels rule out a class of size two, so $2L\ge 15$. The sum of
all ornament labels must be even because each class contributes twice
one of its side sums. At $L=9$ the total is $18n+171$, excluding that length
for every admissible base.

At $L=8$, the sixteen labels split into four triples and one quadruple.
Each triple has a singleton equal to the sum of the other two labels.
The four singletons thus sum to the same value as the eight partner
labels. The four largest labels sum to $4n+58$, and the eight smallest
to $8n+36$. Hence $8n+36\le 4n+58$, so $n\le 5$ and therefore $n=5$.
A singleton side in the quadruple would force the five singleton labels
to sum to $108$, half of $6+\cdots+21=216$. The five largest sum to $95$.
The quadruple must split two against two.

For these sixteen labels, the verified enumeration chooses the four
singleton labels in increasing order and matches each to a disjoint
pair summing to it. Their sum is at least $6+\cdots+13=76$. For the four
unused labels $a<b<c<d$, the only possible equal-sum split is
$a+d=b+c$, because $a+b<c+d$ and $a+c<b+d$. Lean checks that the enumeration
returns eight unsigned partitions and proves that these choices cover
every balanced labeling.

Each partition receives a signed permutation of $1,\ldots,5$. The sign
on a triple specifies the weight of the singleton and the negated weight
of each partner. The two sides of the quadruple have opposite weights
and equal cardinality. Summing the weights around each cycle telescopes
to zero. Thus the four signed singleton weights sum to zero. There are
288 signatures per partition. The omitted magnitude among the four
singletons must be odd, since the unsigned sum of the four is $15$ minus
that magnitude. For omitted magnitude $1$, $3$, or $5$, the equal-sum
pairings are respectively $2+5=3+4$, $1+5=2+4$, and $1+4=2+3$.
A singleton cannot equal half the four magnitudes' sum, which is
respectively $7$, $6$, or $5$ and exceeds the largest remaining magnitude
in each case. Each pairing permits two sign choices and $4!$ orderings,
and the quadruple has two signs, giving $3\cdot 2\cdot 4!\cdot 2=288$.

For a weight map $w$, the recurrence $x_{i+1}=x_{i-1}-w(x_i)$ determines
each directed row from its first two labels. The first row can be rotated
to start at $6$, and the second to start at the least unused label. The
checker tries each possible second label, verifies distinctness and
membership in the allowed set, and checks the two wraparound equations
in each row. Lean proves that a feasible pair must reach this check and
verifies in the kernel that all eight partitions with their signed
assignments fail to give both rows.

The partition enumeration, exact reductions and row checker feed the
refutation `eight_not_mem : ¬ claim`, where `claim` is feasibility at
$L=8$, expressed as `8 ∈ DDMOGFiveNodeFamilies.fiveNodeLengths 2`.
The leastness proof uses this refutation to eliminate the last shorter length.

## Falsifier

A feasible two-cycle labeling of common length below $10$ in the stated
source scope would contradict the lower bound. Failure of label
bijectivity, sign balance or the five-attachment condition in the rows
below would invalidate the stated construction.

## Evidence

The Lean theorem is
`D5/S3/Combinatorics/EdgeLabeling/DDMOGFiveNodeTwoCycles.twoCycles_fiveNode_minimum`
with statement `IsLeast (DDMOGFiveNodeFamilies.fiveNodeLengths 2) 10`.

Use the edgeless base of order five labeled $1,\ldots,5$ and the cyclic rows
$(6,15,7,11,8,14,13,12,9,10)$ and $(16,25,19,21,23,18,22,20,17,24)$.
They use $6,\ldots,25$ exactly once. The predecessor-minus-successor
calculation gives the following sign sides.

| Magnitude | Positive labels | Negative labels | Common sum |
| --- | --- | --- | --- |
| 1 | 18, 24 | 11, 15, 16 | 42 |
| 2 | 9, 13 | 22 | 22 |
| 3 | 10, 23 | 8, 25 | 33 |
| 4 | 7, 12, 19 | 17, 21 | 38 |
| 5 | 20 | 6, 14 | 20 |

Each of the twenty cycle vertices contributes one cross arc, and each of
the five base labels is used. The join has 25 vertices and 40 arcs,
including 20 cycle arcs. At each cycle vertex the cross arc cancels its
internal weight, and at each base vertex the two side sums cancel.

## Triage

### Attainment and its base-order boundary

The minimum over admissible bases is $10$. The same rows work on every
consecutively DDM-labeled oriented base of order five because the
cycle-labeling condition depends on the base only through its order.
Adding $t=n-5$ to each label preserves all internal weights. In the
magnitude-one class the two positive labels now sum to $42+2t$ and the
three negative labels to $42+3t$. For every $n>5$ their difference is
$-t\ne 0$, so these shifted rows fail. Feasibility with different rows at
larger base orders remains open here.

## ASSUMED-UNVERIFIED

Priority beyond the versioned source and the literature checks recorded
in issue #40331 remains unverified.
