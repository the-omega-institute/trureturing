---
slug: agama-2020-complete-sets-conjecture-4-1-refutation
bibkey: agama2020completesets
doi: 10.1007/s13226-020-0433-5
url: https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/CardinalitySumAvoidingSubsets
---

# Refutation of Agama's complete-subset counting conjecture

## Problem

Theophilus Agama's *Complete Sets* makes the following assertion in
Conjecture 4.1. [Journal version, p. 823](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=7) · [arXiv v2, p. 6](https://arxiv.org/pdf/1802.05124v2#page=6)

> Let $C(N)$ be the number of complete subsets of the set
> $H=\{1,2,\ldots,N\}$. Then $C(N)=O(N(\log N)(\log\log N))$.

Agama's Definition 3.1 calls a finite integer set $A$ complete when there is
an integer $b$ such that

$$
\prod_{a\in A}a=b\sum_{a\in A}a.
$$

The sum divides the product over the integers. The count uses every finite
subset of the positive interval, across all cardinalities. The empty set
contributes zero because its sum is zero and its product is one. [Agama library note](../Library/Asymptotics/agama2020completesets.md)

The exact formal claim is

```text
Asymptotics.IsBigO Filter.atTop
  (fun N : ℕ => (completeCount N : ℝ))
  (fun N : ℕ => (N : ℝ) * Real.log N * Real.log (Real.log N))
```

The negation says that for every real $K>0$ and integer $N_0\ge3$ there is
an integer $N\ge N_0$ with $C(N)>K N\log N\log\log N$. Both logarithms
are natural, and their product is positive on the stated tail.

## Motivation

The conjectured scale is contradicted by an injective family of complete
subsets in the original positive interval. For every integer $k\ge3$, the
family has at least

$$
\binom{2k-3}{k-2}
$$

members inside $\{1,\ldots,4k\}$. The frozen motivation module also
encodes interval subsets by complementary pairs, there to count subsets
avoiding a prescribed pair sum. [Frozen interval-subset module](../D5/S3/Combinatorics/CardinalitySumAvoidingSubsets.lean) · [Registered event](https://github.com/the-omega-institute/trureturing/issues/37647#issuecomment-7313379365)

## Gap

The journal version of record, hosted by the Indian National Science Academy,
gives the same definition of completeness (Definition 3.1, p. 818) and
counts all complete subsets of the same interval with the same proposed
upper bound (Conjecture 4.1, p. 823) as arXiv v1 and v2. Both the
complementary-pair proof and the distinct-partition implication below
therefore apply to the journal conjecture. [Definition 3.1](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=2) · [Conjecture 4.1](https://insa.nic.in/writereaddata/UpLoadedFiles/IJPAM/Vol51_2020_3_ART04.pdf#page=7) · [arXiv v1](https://arxiv.org/pdf/1802.05124v1) · [Journal addendum](https://github.com/the-omega-institute/trureturing/issues/37647#issuecomment-7314899024)

Agama's §5 lists the complete triples $\{2,3,5\}$ and $\{2,5,7\}$. His
Theorem 3.2(vi) gives preservation under dilation. Positive dilations of one
fixed positive seed of maximum $M$ contribute $\lfloor N/M\rfloor$ distinct
sets. The Monthly records concern the related divisibility problem, and the
linked OEIS entries count positive triples for a fixed quotient with
repetitions allowed. Gus Wiseman's
OEIS A326156 tabulates the exact interval count through $N=40$. [Agama, §§3–5](https://arxiv.org/pdf/1802.05124v2) · [Monthly problem](https://doi.org/10.2307/2589479) · [Monthly solution](https://doi.org/10.2307/2695283) · [OEIS A063520](https://oeis.org/A063520) · [OEIS A063525](https://oeis.org/A063525) · [OEIS A326156](https://oeis.org/A326156/internal)

## Route

Fix an integer $k\ge3$. For $1\le a<2k$, define

$$
P_a=\{a,4k-a\}.
$$

The pairs are pairwise disjoint, lie in $\{1,\ldots,4k-1\}$, and each has
sum $4k$. Choose a $k$-element index set $I\subseteq\{1,\ldots,2k-1\}$
containing $2$ and $k$, and set $A_I=\bigcup_{a\in I}P_a$. Then

$$
\sum A_I=4k^2.
$$

The forced pairs have product

$$
2(4k-2)\,k(3k)=3(2k-1)\,4k^2,
$$

so the product of $A_I$ is divisible by its sum. Intersecting $A_I$ with
$\{1,\ldots,2k-1\}$ recovers $I$, so the construction is injective. The
$k-2$ free indices give $C(4k-1)\ge\binom{2k-3}{k-2}$ for $k\ge3$.
At $k=3$, the three free choices $1,4,5$ give the sets
$\{1,2,3,9,10,11\}$, $\{2,3,4,8,9,10\}$ and $\{2,3,5,7,9,10\}$.
Each has sum $36$, with respective integer quotients $165,480,525$.

The middle coefficient in row $2k-3$ of Pascal's triangle is at least the
row average, hence

$$
\binom{2k-3}{k-2}\ge\frac{2^{2k-3}}{2k-2}.
$$

For $x\ge12$ set $k=\lfloor x/4\rfloor$ and extend the count by
$C(x)=C(\lfloor x\rfloor)$. Monotonicity gives
$C(x)\ge 4^k/[16(k-1)]$. The inequalities $2^{x/2}\le4\cdot4^k$ and
$16(k-1)\le4x$ yield $C(x)\ge2^{x/2}/(16x)$. The formal refutation also
follows from a quartic lower estimate $C(4k)\ge k^4/24$ for $k\ge6$.
Indeed, the middle coefficient dominates $\binom{2k-3}{4}$ and each
of its four numerator factors is at least $k$. At large $N$ each logarithm
is at most $N$, so an eventual upper bound with constant $K$ would imply
$k^4\le1536Kk^3$ for all sufficiently large $k$.

There is also a direct refutation using triples. Take $t=\lfloor N/5\rfloor$,
$a=2i$ and $b=2t+j$ for $1\le i,j\le t$. The quotient for the triple
$\{a,b,a+b\}$ is $ab/2$. Its maximum is at most $5t$ and its two smallest
members recover $i,j$. This gives $C(N)\ge t^2$, and
$(\log N)(\log\log N)=o(N)$. Dave Benson's 2025
parametrization solves for the last entry as $mS/(P-m)$, where $m$ is the
quotient and $S,P$ are the sum and product of the preceding entries.
For even integer $P$, choosing $m=P/2$ gives the additive largest entry
used in this construction. [Benson's MathOverflow answer](https://mathoverflow.net/a/495578)

For fixed $r\ge3$, take an $(r-1)$-element set
$B\subseteq\{1,\ldots,\lfloor N/[2(r-1)]\rfloor\}$ and put $s=\sum B$.
The set

$$
A(B)=\{2b:b\in B\}\cup\{2s\}
$$

has unique maximum $2s\le N$ and quotient $2^{r-2}\prod_{b\in B}b$,
because its sum is $4s$. Deleting the maximum and halving recovers $B$.
This gives at least $\binom{\lfloor N/[2(r-1)]\rfloor}{r-1}$ complete
$r$-element subsets.

The same map applied to every distinct-part partition of $m\ge2$ other
than the singleton $\{m\}$ yields $C(2m)\ge q(m)-1$. The classical
estimate $q(m)\sim\exp(\pi\sqrt{m/3})/(768m^3)^{1/4}$ thus implies
$C(N)=\Omega(N^{-3/4}\exp(\pi\sqrt{N/6}))$. The partition estimate
predates Agama's conjecture. The injection gives its implication for
Agama's count. [DLMF 26.10.16](https://dlmf.nist.gov/26.10.E16) · [2016 reference, p. 8](https://arxiv.org/pdf/1509.08708v3#page=8)

## Falsifier

A proof of the literal big-O claim for the same `completeCount` would
contradict the formal result. A failure of pairwise disjointness, forced-pair
divisibility, recovery of the index set, or the quantification over every
$k\ge3$ would invalidate the complementary-pair event. The construction
does not determine the optimal asymptotic growth of $C(N)$ or its density
among all subsets.

## Evidence

The public proof gives the binomial lower bound and records the one-thread
Lean replay of the exact negation. The companion formalization implements
`completeCount` as the filtered powerset of `Finset.Icc (1 : ℤ) (N : ℤ)`,
defines `claim : Prop` using Mathlib's `Asymptotics.IsBigO`, and proves
`result : ¬ claim`. [Public proof and replay](https://github.com/the-omega-institute/trureturing/issues/37647#issuecomment-7313648078) · [Companion formalization](https://github.com/the-omega-institute/trureturing/pull/37690)

The checked axiom closure consists of
`propext`, `Classical.choice`, and `Quot.sound`. The independent review's
Lean evidence also checks the all-real-endpoint lower bound under the
convention $C(x)=C(\lfloor x\rfloor)$ and the exact non-big-O conclusion.
The partition and fixed-cardinality deductions above are given in prose.

## Triage

`theorem`. Agama's Conjecture 4.1 is refuted. The registered event,
which asserts the complementary-pair bound and its contradiction to the
conjecture, is proved. Agama supplied the problem and examples. The GPT Pro
search seat supplied the complementary-pair construction, and the
independent review verified its scope and prior-work context. [Registered terminal](https://github.com/the-omega-institute/trureturing/issues/37647#issuecomment-7314540682)

## ASSUMED-UNVERIFIED

The literature review covered the versioned preprints, the journal version
of record, citation indexes, MathOverflow and OEIS, the linked Monthly
records, distinct-partition references, MathDB and repository sources.
The full Monthly solution required access.
Priority for the complementary-pair construction and its exponential
bound remains unverified. The sharp growth rate of $C(N)$ and the limiting
density $C(N)/2^N$ are unresolved by these lower bounds.
