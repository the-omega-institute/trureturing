---
slug: weinstein-2023-interval-partition-balance
bibkey: weinstein2023fibonaccipartitions
doi: 10.46298/cm.10769
url: https://arxiv.org/abs/2009.03725v5
triage: theorem
motivation_gids:
  - D5/S1/Digit/WeinsteinPartitions/IntervalResidueBalance.result
---

## Problem

F. V. Weinstein's Conjecture 3.3 concerns the Fibonacci sequence
$f_1=1$, $f_2=2$, $f_{k+2}=f_{k+1}+f_k$. For every pair of positive
integers $a\le b$ and every positive integer $n$, let $r_i$ count
unordered partitions of $n$ into distinct terms from
$\{f_a,\ldots,f_b\}$ whose number of parts is congruent to $i$ modulo
three. The conjecture asserts $r_i-r_j\le 1$ for every ordered pair
$i,j\in\{0,1,2\}$ and $(r_0-r_1)(r_0-r_2)(r_1-r_2)=0$. Thus each
pair of counts differs by at most one, and at least two counts are equal.
[Weinstein, DOI 10.46298/cm.10769](https://doi.org/10.46298/cm.10769) · [arXiv:2009.03725v5, Conjecture 3.3, p. 207](https://arxiv.org/pdf/2009.03725v5#page=5)

## Motivation

Shallit's Theorem 2 uses Berstel's normalization transducer, linear
representations constructed with Walnut, and a finite semigroup
computation to bound the cyclic differences for unrestricted Fibonacci
part sizes. Weinstein's Theorem 3.1 proves that the unrestricted
generating polynomial is 3-special by applying the tridiagonal
determinant Theorem 2.6. It gives both the bound and the vanishing
product for the unrestricted counts.
[Shallit, arXiv:2007.14930v2, §6, Theorem 2, p. 7](https://arxiv.org/pdf/2007.14930v2#page=7) · [Weinstein, Definition 2.2, p. 204](https://arxiv.org/pdf/2009.03725v5#page=2) · [Theorem 2.6, p. 205](https://arxiv.org/pdf/2009.03725v5#page=3) · [Theorem 3.1, p. 206](https://arxiv.org/pdf/2009.03725v5#page=4)

## Gap

Conjecture 3.3 imposes both a lower and an upper bound on allowed
indices. Restricting the set of parts changes which partitions
contribute to each count. The proof bounds the restricted counts
using Berstel's transition table
with the interval restriction built into the input word.
[Weinstein, Theorem 3.1, p. 206](https://arxiv.org/pdf/2009.03725v5#page=4) · [Conjecture 3.3, p. 207](https://arxiv.org/pdf/2009.03725v5#page=5) · [Shallit, §3, Figure 1 and equation (1), p. 2](https://arxiv.org/pdf/2007.14930v2#page=2)

## Route

Write $F_0=0$, $F_1=1$, so $f_k=F_{k+1}$. With $s=a-1$ and
$L=b-a+1$, a partition is a subset of the $L$ positions $i=0,\ldots,L-1$
with weights $F_{s+i+2}$. For an occupied pair $i,i+1$ with largest
starting index, $i+2$ is vacant, since otherwise $i+1,i+2$ would be a
pair with larger starting index. Replacing $i,i+1$ by $i+2$ preserves
the sum at every shift $s\ge 0$ by the Fibonacci recurrence. Each carry
decreases the number of occupied positions by one, so the process ends
at a nonadjacent set. At any fixed shift, its indices are at least $2$,
and Zeckendorf uniqueness determines that set from its sum. Hence two
finite position sets have equal sums at shift $s$ if and only if their
normalized sets coincide, which is also the criterion at shift zero.
The original subsets supply the cardinalities for counting parts.
[Weinstein, §1, p. 203](https://arxiv.org/pdf/2009.03725v5#page=1) · [Shallit, §2, p. 2](https://arxiv.org/pdf/2007.14930v2#page=2)

If a partition exists, take the Zeckendorf representation of its
unshifted sum. The largest unshifted input sum is
$\sum_{i=0}^{L-1}F_{i+2}=F_{L+3}-2$, so every Fibonacci index in that
representation is at most $L+2$. The canonical target therefore fits
in $L+1$ bits, including leading zeros as needed. By shift invariance
its value at shift $s$ is $n$. The input has a forced zero at position
$L$ because that position lies outside the interval. The target's bit
there can be either zero or one. For $L=2$ at shift zero, the input
$011$ for $1+2$ has canonical target $100$.
[Shallit, §2 and §3, Figure 1, p. 2](https://arxiv.org/pdf/2007.14930v2#page=2)

Berstel's transducer reads pairs of bits from most to least significant,
with the input bit first. At the forced leading zero, the pair $(0,0)$
takes the initial state $A$ to $A$, and $(0,1)$ takes it to $B$.
Before reading the pair $(x,y)$ of weight $F_k$, the signed
input-minus-target prefix difference is $pF_{k+1}+qF_k$. Reading the
pair adds $(x-y)F_k$, so the outgoing difference is
$(p+q+x-y)F_k+pF_{k-1}$. On a legal transition this gives the next
state's coefficients $(p+q+x-y,p)$ for the weights $F_k,F_{k-1}$.
The states $A,D$ have coefficients $(0,0)$, $B$ has $(-1,0)$, and $C$
has $(0,-1)$.
A rejected transition on a canonical target leaves a surplus of at
least $F_k$ or a deficit of at least $F_{k+1}$. The remaining canonical
target suffix has value less than $F_k$, and the remaining input suffix
has value less than $F_{k+1}$, so neither suffix can cancel the
corresponding discrepancy. With no bits left, the prefix difference
must itself be zero, which holds exactly at $A$ or $D$. The initial
state $A$ has zero prefix difference, so for equal-length words with
a canonical target, acceptance from $A$ is equivalent to equality of
shifted values.
[Shallit, §3, Figure 1 and equation (1), p. 2](https://arxiv.org/pdf/2007.14930v2#page=2)

The forced input zero has weight $1$ in the count by number of parts.
For the remaining $L$ target bits, start with unit weight at $A$ or $B$
as determined by the leading target bit. For each subsequent target bit,
follow every legal transition for input zero with weight unchanged and
for input one with weight multiplied by $t$. In
$\mathbb Z[t]/(t^2+t+1)$, a weight $u+vt$ is represented by $(u,v)$ and
multiplication by $t$ sends $(u,v)$ to $(-v,u-v)$. The transducer updates
a row $(A,B,C,D)$ of weights by
$(A+tC+D,C,tB,0)$ for target bit zero and by $(0,A+tC,0,tA)$ for target
bit one. The accepting weight is the sum of the entries at $A$ and $D$.
Each accepted word occurs once in the enumeration. Reading its occupied
positions is a bijection with the interval partitions, and the number
of input ones equals the number of parts. Thus the accepting weight is
the sum of $t^{|S|}$ over the interval partitions $S$. Since $t^3=1$
and $t^2=-1-t$, this weight is $(r_0-r_2)+(r_1-r_2)t$.
[Shallit, §3, Figure 1, p. 2](https://arxiv.org/pdf/2007.14930v2#page=2) · [Lean weighted recognizer](../D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.lean)

Lean checks a finite table containing both initial rows. Both bit
updates preserve membership in the table, and each row's accepting
weight belongs to $\{0,\pm1,\pm t,\pm t^2\}$. Induction on the target
word gives this weight restriction for every length $L$. The seven
coefficient pairs are $(0,0)$, $\pm(1,0)$, $\pm(0,1)$ and $\pm(1,1)$.
For each pair $(u,v)$, the differences $u$, $v$, and $u-v$ have
absolute value at most one and at least one of them is zero. They
are $r_0-r_2$, $r_1-r_2$, and $r_0-r_1$, respectively, giving both
clauses. If the interval has no partition of $n$, all three counts
are zero.
[Lean weighted recognizer](../D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer.lean)

## Falsifier

A positive target and positive index interval with a pair of residue
counts differing by at least two, or with a nonzero product of the
three signed differences, would refute the corresponding clause.
[Weinstein, Conjecture 3.3, p. 207](https://arxiv.org/pdf/2009.03725v5#page=5)

## Evidence

The canonical Lean theorem `WeinsteinFullClaim.result` quantifies over
$a,b,n\in\mathbb N$ with $0<a$, $a\le b$, and $0<n$. It gives the
ordered inequalities and product identity over the integers. Its
`residueCount` filters the powerset of the $L$ allowed positions by
shifted weight $n$ and then by cardinality modulo three. The proof
identifies those counts with the weighted recognizer's readout for
$s=a-1$ and $L=b-a+1$ in the case where a partition exists and proves
the zero counts in the empty case.
[Canonical Lean theorem](../D5/S1/Digit/WeinsteinPartitions/IntervalResidueBalance.lean) · [Problem #41632](https://github.com/the-omega-institute/trureturing/issues/41632)

The scoped Lean report lists exactly `propext`, `Classical.choice`,
and `Quot.sound` in the theorem's axiom closure. The theorem's Reg
binding is `declared_validated` with a source-equivalence bridge.
[Reg binding](../Reg/D5/S1/Digit/WeinsteinPartitions/IntervalResidueBalance.lean)

## Triage

`theorem` covers both clauses for every positive interval and every
positive target. The finite table certifies transitions used in an
induction over arbitrary target words. The bound of one is sharp.
At the singleton interval and target $(a,b,n)=(1,1,1)$, the Reg proof
gives $(r_0,r_1,r_2)=(0,1,0)$, so $r_1-r_0=1$.
[Reg singleton counts](../Reg/D5/S1/Digit/WeinsteinPartitions/IntervalResidueBalance.lean#L38-L41)

## ASSUMED-UNVERIFIED

Publication priority for the interval theorem is unknown.
