---
slug: grinberg-mao-2024-identity-product-bracelets
bibkey: grinbergmao2024identityproduct
doi: 10.48550/arXiv.2405.08937
url: https://arxiv.org/abs/2405.08937
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/GroupWords/IdentityProductBracelets.card_orbits
---

# Dihedral orbits of identity-product tuples

## Problem

Grinberg and Mao ask for the number of dihedral orbits of ordered
identity-product tuples over a finite group $G$. For each positive integer
$n$, let $X_n(G)$ consist of tuples satisfying $a_1\cdots a_n=1$ in the given
order. The right shift
sends $(a_1,\ldots,a_n)$ to $(a_n,a_1,\ldots,a_{n-1})$ and the reflection
sends it to $(a_n^{-1},\ldots,a_1^{-1})$. The authors ask “Here, again, we
can ask for the number of orbits” in the final paragraph of v1 §9. The
question reappears in v4 §11 and in the published journal article, §11, p. 29.
[Version 1](https://arxiv.org/html/2405.08937v1#S9.p3) · [Version 4](https://arxiv.org/html/2405.08937v4#S11.p1) · [Journal article](https://cs.uwaterloo.ca/journals/JIS/VOL29/Grinberg/grinberg2.pdf#page=29)

## Motivation

Theorem 3.1 counts orbits under rotations. The dihedral action adds
reflections and retains the order constraint on products in nonabelian
groups. [Cyclic count](https://arxiv.org/html/2405.08937v4#S3.Thmtheorem1)

## Gap

The rotation count supplies the rotation terms in Burnside's numerator.
The dihedral count also requires the sizes of the reflection fixed sets.
[Preregistration and literature scope](https://github.com/the-omega-institute/trureturing/issues/39488)

## Route

For a finite group $G$, write $q=|G|$ and $t_e=|\{a\in G:a^e=1\}|$.
For $n\geq 1$, put $d_k=\gcd(n,k)$. Then the rotation sum is
$S_n=\sum_{k=0}^{n-1} t_{n/d_k}q^{d_k-1}$. Grouping shifts by their order
also gives $\sum_{e\mid n}\varphi(e)t_eq^{n/e-1}$. Exactly $\varphi(e)$
shifts have order $e$ in the cyclic rotation group, and their gcd with
$n$ is $n/e$.

For $n=2m+1$, conjugate the reflection by a rotation to $sr(0)$. In those
coordinates, the first $m$ entries determine the tuple. The middle entry is
one and the suffix is the reverse of the prefix with its entries inverted.
Conjugacy transfers the fixed-set size $q^m$ to each reflection, so
$R_n=nq^m$. For $n=2m>0$, each of the $m$ fixed-position-free reflections
contributes $q^m$. For a representative
with two fixed positions, choose a list $U$ of length $m-1$ with ordered
product $u$ and an element $a$ whose square is one. The other fixed entry
is $u^{-1}a^{-1}u$. There are $m$ such reflections, giving
$R_n=m(q^m+t_2q^{m-1})$ in the even case.

## Falsifier

A direct orbit count at any finite group and positive length that differs
from $(S_n+R_n)/(2n)$ would contradict the formula. Here $S_n$ can be
evaluated as the totient divisor sum above.

## Evidence

The Lean word carrier is a subtype of lists with the prescribed length
and ordered product. The dihedral action is indexed by left shifts, so
$r(-1)$ acts as the paper's right shift. The generator $sr(0)$ reverses
and inverts. Burnside's lemma applies to the quotient by the orbit
relation. [Lean theorem](../D5/S3/Combinatorics/GroupWords/IdentityProductBracelets.lean) · [Library note](../Library/ArithUnits/grinbergmao2024identityproduct.md)

## Triage

### What the settlement shows

**Proved.** For every finite group and positive length,
$$
(2n)|X_n(G)/D_n|=\sum_{d\mid n}\varphi(d)t_dq^{n/d-1}+R_n.
$$
This gives exact division, including for the nonfaithful actions at lengths
1 and 2, which give counts $1$ and $(q+t_2)/2$, respectively. Even lengths
have a reflection class with two fixed positions whose entries must square
to one.
The ordered product then forces one fixed entry from the other by
conjugation. Theorem 3.1 concerns rotations and its count is one input
to the dihedral formula.

## ASSUMED-UNVERIFIED

Historical priority beyond the bounded literature search remains unverified.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/39488)
