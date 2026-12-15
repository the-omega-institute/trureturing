---
slug: psw-three-block-permanental-inequality
bibkey: pan2026permanentalbruhat
doi: 10.48550/arXiv.2610.04809
url: https://arxiv.org/abs/2610.04809v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permanental/PanSkanderaWangAllSplits.result
---

# Pan–Skandera–Wang's three-block permanental inequality

## Problem

Conjecture 10.1 concerns the antiadjacency matrix $A$ of an $n$-element
unit interval order labeled as in §2. Write $p(S)=\operatorname{per}(A_{S,S})$
and $R_r=\{i\in[1,n]:i\equiv r\pmod 3\}$. For all integers
$1\le h_1<h_2\le n$, the conjecture asserts

$$
p(R_0)p(R_1)p(R_2)\le p([1,h_1])p([h_1,h_2])p([h_2,n]).
$$

The middle interval contains both cuts. The case $h_2=n$ includes
the final singleton $\{n\}$. At $n=2$ the empty class $R_0$ contributes one.
[Conjecture 10.1](https://arxiv.org/pdf/2610.04809v2#page=62) · [Issue #44532](https://github.com/the-omega-institute/trureturing/issues/44532)

## Motivation

The two-block result compares a disjoint initial split with parity for
all real totally nonnegative matrices. In Conjecture 10.1 the comparison
uses two shared endpoints and the row-prefix structure of the unit
interval order.
[All-split result](../D5/S3/Combinatorics/Permanental/PanSkanderaWangAllSplits.lean) · [Theorem 9.11](https://arxiv.org/pdf/2610.04809v2#page=61)

## Gap

Theorem 6.4 bounds the modulo-three product by the parity product.
Conjecture 10.1 requires comparison with a separate product for every pair
of cuts. To obtain that product from disjoint blocks, the two added indices
must preserve the permanent inequalities.
[Theorem 6.4, §6](https://arxiv.org/pdf/2610.04809v2) · [Matrix class](../Library/LinearAlgebra/pan2026permanentalbruhat.md#matrix-class-and-labeling)

## Route

Process a principal set's rows in increasing order. Its nested allowed
column sets contain all previously chosen columns, giving the row factor
$|\{j\in S:i\le j\le b_i\}|$ for each $i\in S$. Multiply these factors
to obtain $p(S)$.

At threshold $w+1$, a row qualifies in its residue class exactly when
its prefix reaches distance $3w$. If $j$ is the last qualifying row,
$j+3w\le b_j\le n$ supplies the $2w$ following rows. Monotonicity of the
prefix endpoints makes those rows qualify at distance $w$. Each of the
two cuts can remove at most $w$ rows from that distance-$w$ count.
This proves threshold domination for the disjoint blocks, hence
coordinatewise domination of the sorted factors and their product.

Extend each allowed permutation of the middle or final disjoint block
by fixing the respective new index $h_1$ or $h_2$. The diagonal entry
at that index is one, so each extension contributes to the permanent
on the corresponding closed interval.

## Falsifier

A nondecreasing row-endpoint vector $i\le b_i\le n$ and valid cuts
with $p(R_0)p(R_1)p(R_2)>p([1,h_1])p([h_1,h_2])p([h_2,n])$
would disprove the inequality. Principal index sets are taken before
the permanent, with both occurrences of each shared endpoint retained.

## Evidence

The all-orders staged proof uses Mathlib's actual permanent and has
axiom closure `propext`, `Classical.choice`, and `Quot.sound` as
recorded in the staged check. The publication statements are
`PSW.PanSkanderaWangThreeBlocks.conjecture_10_1` and
`PSW.PanSkanderaWangThreeBlocks.principalPermanent_eq_rowFactor_prod`.
Their matrix entries and principal permanents are real, and the sets
in the inequality use the printed index `i.val + 1`.
[Preregistered statement and proof route](https://github.com/the-omega-institute/trureturing/issues/44532)

## Triage

Theorem. Tier 1 as a named conjecture in the open-problems section
of the paper. The proposed admission basis is `open-problem-resolution`.
The inequality quantifies over every order and every admissible pair
of cuts. The factorization handles every principal index set.
[Conjecture 10.1](https://arxiv.org/pdf/2610.04809v2#page=62)

## ASSUMED-UNVERIFIED

Priority beyond the bounded literature and local searches remains
unverified. The publication statements and their Reg bindings require
verification on the production owner.
