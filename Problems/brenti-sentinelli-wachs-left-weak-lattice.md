---
slug: brenti-sentinelli-wachs-left-weak-lattice
bibkey: brentisentinelli2022wachs
doi: null
url: https://arxiv.org/abs/2212.04932v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permutation/WachsWeakOrder/ProblemOne.problem_one
---

# The lattice of odd Wachs permutations in left weak order

## Problem

Brenti and Sentinelli ask whether $(W(S_{2m+1}),\le_L)$ is a lattice
for every positive integer $m$. A Wachs permutation is a bijection of
$[2m+1]$ satisfying $|w^{-1}(i)-w^{-1}(i^*)|\le 1$ for each
$i\in[2m]$. Here $i^*=i-1$ for even $i$ and $i^*=i+1$ for odd $i$
in that range. The largest value is unpaired. The authors report
verification through $m=4$. [Definition, p. 5](https://arxiv.org/pdf/2212.04932v1#page=5) ·
[Problem 1, p. 37](https://arxiv.org/pdf/2212.04932v1#page=37) ·
[Preregistration #38337](https://github.com/the-omega-institute/trureturing/issues/38337)

## Motivation

The defining adjacency of the paired values restricts which permutations can
serve as bounds in left weak order. The problem asks whether those bounds
still exist for all odd degrees.

## Gap

For instance, the Wachs permutations $12435$ and $51234$ have ambient
left weak join $51324$, whose values $1$ and $2$ are separated.
The ambient join can therefore leave the Wachs set.

## Route

Every pair of Wachs permutations of odd degree has a least upper bound
and a greatest lower bound in the induced left weak order. The
quantification includes $m=0$, when the set contains only the identity.
The endpoints and all competitors for the bounds are Wachs permutations.
Write $I(w)$ for the set of position pairs $i<j$ such that $w(i)>w(j)$.
An inversion of $v u^{-1}$ is a pair of values in increasing order whose
inverse images under $u$ give a position pair on which $u$ and $v$
disagree. This bijection gives
$\ell(vu^{-1})=|I(v)\setminus I(u)|+|I(u)\setminus I(v)|$.
Thus $\ell(vu^{-1})+\ell(u)=\ell(v)$ exactly when $I(u)\subseteq I(v)$.
[Type-A length, p. 4](https://arxiv.org/pdf/2212.04932v1#page=4) ·
[Length proof](../D5/S3/Combinatorics/Permutation/WachsWeakOrder/WeakLength.lean)

Choose the last common odd position $r$ that is a left-to-right maximum
in both inputs. In every Wachs common upper bound, the singleton is at
or before $r$ and every position after $r$ is inverted with $r$. Partition
the positions into the singleton at $r$ and consecutive pairs on both
sides. Put a forward edge between two blocks if either input has a
cross-block inversion there, or if the first block is the singleton.
The edge relation is cotransitive, and its transitive closure both remains
cotransitive and forces all its cross-block inversions in every Wachs
common upper bound. A block ranking realizes exactly this closure and
assigns the largest rank to the singleton. Expand its ranks into the
paired values, reversing each pair precisely when either input inverts
its positions. The resulting Wachs permutation realizes the least upper
bound. [Join construction](../D5/S3/Combinatorics/Permutation/WachsWeakOrder/Join.lean)

The identity is a common lower bound. Choose a Wachs common lower bound
of maximum inversion count. Its join with any other common lower bound
is another common lower bound, and contains its inversion set. Maximality
of the count forces equality of those sets, so the chosen lower bound is
greatest. Conjugation by $i\mapsto i+1$ transports both bounds to the
one-based carrier and preserves the source predicate and length.
[Meet proof](../D5/S3/Combinatorics/Permutation/WachsWeakOrder/Lattice.lean) ·
[One-based bridge](../D5/S3/Combinatorics/Permutation/WachsWeakOrder/ProblemOne.lean)

## Falsifier

An odd degree and two one-based Wachs permutations with no least upper
bound or no greatest lower bound among the Wachs permutations would
contradict the statement.

## Evidence

The theorem and the two equivalences connecting the one-based predicate
and Coxeter-length order to the construction are formalized in Lean.
[Lean statement](../D5/S3/Combinatorics/Permutation/WachsWeakOrder/ProblemOne.lean)

## Triage

Theorem for every odd degree in the induced left weak order.

## ASSUMED-UNVERIFIED

Historical priority is unverified.
