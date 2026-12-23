---
slug: muhie-otera-russo-2025-conjecture-4-3-existence
bibkey: muhieoterarusso2025breadth
doi: 10.48550/arXiv.2506.19675
url: https://arxiv.org/abs/2506.19675v1
triage: theorem
motivation_gids:
  - D5/S3/FiniteGroups/Partitions/MuhieOteraRussoBreadth
---

# Muhie–Otera–Russo Conjecture 4.3, existence assertion

## Problem

The second sentence of Conjecture 4.3 reads as follows.

> It might be possible that H contains also simple groups and nonsimple groups, which do not possess necessarily a nontrivial partition.

The assertion asks for a simple finite group and a nonsimple finite group in
$\mathcal H$, each without a nontrivial partition. The first sentence asks
whether all the groups of Theorem 2.1 lie in $\mathcal H$.
[Source, p. 13](https://arxiv.org/pdf/2506.19675v1#page=13) · [#37369](https://github.com/the-omega-institute/trureturing/issues/37369)

## Motivation

Membership in $\mathcal H$ means $|G|\le B(G)(B(G)+1)$ by (1.7). By (1.1)–(1.3),
$B(G)$ is the maximum of $|\{x\in G:x^d=1\}|/d$ over the positive divisors
$d$ of $|G|$. Frobenius divisibility identifies these quotients with natural
division. Definition 1.2 requires unique membership for every nonidentity
element in a family of nontrivial subgroups. A nontrivial partition has at least
two distinct members.

## Gap

The universal assertion in the first sentence of Conjecture 4.3 remains open
in this formalization. The [partition-breadth dossier](muhie-otera-russo-2025-partition-breadth.md)
describes the three family cases and the scope still outstanding.

## Route

Mathlib supplies simplicity of $A_7$. The $280$ even permutations of cycle
type $(3,3)$ are cube roots of the identity, so $B(A_7)\ge93$ and
$2520\le93\cdot94$. Shared nonidentity powers force one member of any
hypothetical partition to contain elements of orders $3,4,5,7$. That
member has order divisible by $420$ and index at most six. By simplicity
the coset action of a proper subgroup would be faithful, which would
imply $2520\le6!$.

For $Q_8\times C_2$, the kernel of the projection onto $Q_8$ is proper and
nontrivial. Three generators share the square $(-1,1)$, so they lie in the
same member of a hypothetical partition. They generate the product, which
would make the partition trivial. There are four square roots and sixteen
fourth roots of the identity. The local breadth at four is four, and the
divisors at least four give local breadth at most four by the group order.
The divisors one and two also give local breadth at most four. Thus
$B(Q_8\times C_2)=4$ and $16\le4\cdot5$.

## Falsifier

Either conjunct would fail if every finite group of the specified simplicity
status and without a nontrivial partition failed the breadth bound. For the
two explicit witnesses, a mistaken order or root count, a failure of the
claimed simplicity status, or a nontrivial partition would defeat the
corresponding proof route.

## Evidence

| Source requirement | Lean counterpart |
| --- | --- |
| Two finite groups | Two independent typed existential binders, each with a carrier, group structure and finiteness proof. |
| Simple and nonsimple | `IsSimpleGroup G` in the first branch and its negation in the second. |
| Without a nontrivial partition | `¬ Nonempty (NontrivialSubgroupPartition G)` in each branch. |
| Membership in $\mathcal H$ | `Nat.card G ≤ globalBreadth G * (globalBreadth G + 1)` in each branch. |

The Lean declaration is
`D5/S3/FiniteGroups/Partitions/MuhieOteraRussoExistence.exists_simple_and_nonsimple_nonpartitioned`.

## Triage

Proved. The two witnesses show that the breadth class contains groups of
both simplicity statuses outside the partitioned families. The proof of
absence of a partition in each case uses the uniqueness of the member
containing a nonidentity power.

Open. The first sentence asks about all the groups in Theorem 2.1.

## ASSUMED-UNVERIFIED

Publication priority beyond the pinned source and the bounded literature
search recorded in #37369 remains unverified.
