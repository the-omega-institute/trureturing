---
slug: sun-2013-circular-coprime-permutation
bibkey: sun2013additive
doi: 10.48550/arXiv.1309.1679
url: https://arxiv.org/abs/1309.1679
triage: theorem
motivation_gids:
  - D5/S3/Arith/SunCircularPrimitivePermutationRefutation.result
---

# Sun’s Conjecture 3.9 on circular coprime permutations

## Problem

Zhi-Wei Sun, *Some new problems in additive combinatorics*, *Nanjing Univ. J.
Math. Biquarterly* **36** (2019), no. 2, 134–155, states the following in
Conjecture 3.9, p. 12 of arXiv:1309.1679v9. [Pinned text](https://arxiv.org/pdf/1309.1679v9#page=12)

> For any positive integer $n\ne 2,4$, there exists a permutation
> $i_0,i_1,\ldots,i_n$ of $0,1,\ldots,n$ with $i_0=0$ and $i_n=n$ such that
> all the $n+1$ adjacent sums $i_0+i_1,i_1+i_2,\ldots,i_{n-1}+i_n,i_n+i_0$
> are coprime to both $n-1$ and $n+1$.

## Motivation

The two coprimality requirements must hold on every edge of a single cycle
with prescribed endpoints. The related Conjecture 3.8 asks for primitive
adjacent products with an offset over finite fields. OEIS A228886 records
counts for the sum problem. [Conjecture 3.8 refutation](../Blueprint/D5/S3/Arith/SunCircularPrimitivePermutationRefutation.md) · [OEIS A228886](https://oeis.org/A228886)

## Gap

Sun gives two alternating constructions for odd $n$ in Remark 3.9(ii).
Even sizes require a family that handles both gcd conditions at once and
covers every even $n\ge 6$. [Remark 3.9(ii)](https://arxiv.org/pdf/1309.1679v9#page=12) · [Issue #44377](https://github.com/the-omega-institute/trureturing/issues/44377)

## Route

For even $n$, use paths from $0$ to $n$ with each label used once. Their
nonclosing adjacent sums have offsets from $n$ in $\{-3,-2,0,3\}$, with
$+2$ also allowed when $3\mid n$. The seeds at $6,8,10,12,14,16$ represent
all even residues modulo $12$.

To extend a path to $N=n+12$, shift the old labels by six and prepend
$(0,N-2,5,N-5,2,N-4,4,N-1,1,N-3)$, then append $(3,N)$.
The shifted path uses exactly $6,\ldots,N-6$. The prefix and suffix
partition the other labels and give the required endpoints. Each shifted
sum grows by $12$, preserving its offset. The prefix has offsets
$(-2,3,0,-3,-2,0,3,0,-2)$. The join to $6$ has offset $3$ and the
edges $N-6\to3\to N$ have offsets $-3,3$. This preserves the path
condition, since $3\mid N$ exactly when $3\mid n$.

Both moduli are odd. Offsets $-3,0,3$ yield differences of $1,2$, or $4$
from either modulus. The offset $-2$ is allowed when $3\nmid n+1$ and
$+2$ when $3\nmid n-1$. If $n\equiv2\pmod3$, the constructed path has
no $+2$ offset. Reverse it and complement each label $x$ to $n-x$.
This preserves the endpoints and changes every sum $s$ to $2n-s$, so
each $-2$ becomes an admissible $+2$.

For odd $n=2k+1\ge3$, the first path in Remark 3.9(ii) puts the pairs
$(n-2-2j,2+2j)$ between $0$ and $n$, for $0\le j<k$. These pairs exhaust
the interior labels, and the nonclosing sums belong to
$\{n-2,n,2n-1\}$. The two exceptional sums are coprime to $n-1$ and have
gcd $\gcd(3,n+1)$ with $n+1$. This path applies when $n\equiv1,3\pmod6$.
The second path puts the pairs $(1+2j,n-1-2j)$ between the endpoints over
the same range. Its nonclosing sums belong to $\{1,n,n+2\}$ and it
applies when $3\nmid n-1$, covering $n\equiv3,5\pmod6$.

The closing sum of every path is $n$, which is coprime to both neighbours
of $n$. At $n=1$ the permutation $(0,1)$ gives two sums of $1$, with
moduli $0$ and $2$.

## Falsifier

A counterexample to the conjecture would give a positive size other than
$2$ and $4$ at which every endpoint-preserving permutation has a cyclic
edge sum with a nontrivial gcd with at least one modulus. The splice
would fail if its three pieces repeated or omitted a label, or if one of
the new joins lay outside the offset condition.

## Evidence

The Lean statement uses an equivalence on `Fin (n + 1)` to express the
permutation and fixes the images of zero and `Fin.last n`. The two gcd
equalities range over every `finRotate` edge. Appending the initial zero
to each list supplies the closing edge, and a shared conversion uses
list membership and distinctness to produce the equivalence.
[Lean source](../D5/S3/Combinatorics/CycleSums/SunCircularCoprimePermutation.lean)

## Triage

The construction covers every size in Conjecture 3.9. The even seeds are
base cases for the unbounded induction. Remark 3.9(i) poses a separate
variant with moduli $2n-1$ and $2n+1$. [Conjecture and Remark 3.9](https://arxiv.org/pdf/1309.1679v9#page=12)

## ASSUMED-UNVERIFIED

The bounded literature screen in the preregistration found no published
proof of the full even range. Publication priority beyond that screen
remains unverified. [Issue #44377](https://github.com/the-omega-institute/trureturing/issues/44377)
