---
slug: ates-2026-c9-kernel-problem-7-1-b
bibkey: ates2026cosetgenerators
doi: 10.48550/arXiv.2612.18299
url: https://arxiv.org/abs/2612.18299v1
triage: theorem
motivation_gids:
  - D5/S3/FiniteGroups/CosetActions/FixedCosetBranching
---

# Ateş, Problem 7.1(b) for the cyclic group of order nine

## Problem

> When κ does not preserve the cosets and some θₓⁿ ≠ id, determine the kernel of G → Mₙ.

This dossier asks for the kernel for each of the eighteen families cited on
printed page 33 with $G=\mathbb Z/9\mathbb Z$, $H=3G$, and $n=3$. The general
kernel question remains open. [Problem 7.1(b)](https://arxiv.org/pdf/2612.18299v1#page=33)

## Motivation

The frozen FixedCosetBranching theorem relates fixed left cosets to
conjugacy into the subgroup. This motivates tracking the induced action on
cosets and the behavior inside each coset. In Ateş's order-nine example,
all eighteen families induce negation on the quotient. The kernel question
asks whether the subgroup of order three survives after the state cubes
are imposed.

## Gap

Ateş reports that permutation representations bound the kernel by $H$ in
these cases. The remaining question is which families kill $H$ and which keep
the natural image of $G$ faithful.

## Route

Reduction to $\mathbb Z/3\mathbb Z$ via $A_g\mapsto\bar g$ and
$X_i\mapsto-i$ bounds the kernel by $H$. For $r=-1$, conjugation by $X_0$
inverts $A_3$. The relations $X_0^3=A_3^3=1$ then force $A_3=1$.

For $r=1$, take $D=\operatorname{diag}(4,4,6)$ and the cyclic permutation
matrix $P$ sending $e_1\mapsto e_2\mapsto e_3\mapsto e_1$ in
$\mathrm{SL}_3(\mathbb F_{19})$. The assignments $A_g\mapsto D^g$ and
$X_i\mapsto D^{-\kappa(t_i)}P D^{t_i}$ respect the group table, the mixed
relations, and the state cubes. Since $D$ has order nine, this representation
detects every nonzero element of $G$. [State expression (11)](https://arxiv.org/pdf/2612.18299v1#page=6)

## Falsifier

A counterexample would be an admissible family outside the claimed
parametrization, two distinct parameter triples giving the same family,
or a family with a kernel different from the stated one. Since the kernel
lies in $H$, a kernel discrepancy would amount to $A_3=1$ for some $r=1$
family or $A_3\ne 1$ for some $r=-1$ family in the full presentation of $M_3$.

## Evidence

The Lean declarations
`D5/S3/FiniteGroups/CosetActions/AtesC9Kernel.problem71b_family_iff` and
`D5/S3/FiniteGroups/CosetActions/AtesC9Kernel.ates71b_c9` give the family
classification and the pointwise kernel condition in the presented group.
[Issue #44366](https://github.com/the-omega-institute/trureturing/issues/44366)

## Triage

The admissible families in this branch are uniquely parameterized by
$r\in\{1,-1\}$ and $a,b\in\{0,1,2\}$. Their base output is given modulo nine by

$$
\kappa(3h)=3rh,\qquad
\kappa(1+3h)=2+3a+3rh,\qquad
\kappa(2+3h)=1+3b+3rh .
$$

Writing $t_i\in\{0,1,2\}$ for the representative of $i\in\mathbb Z/3\mathbb Z$,
the outputs are $\theta_i(g)=\kappa(t_i+g)-\kappa(t_i)$. They all induce
negation on $G/H$, so their third iterates move the residue of $1$.

The kernel is trivial in the nine families with $r=1$ and equals $H$ in the
nine families with $r=-1$. The target $M_3$ has the full table of $G$, the
mixed relations $X_iA_g=A_{\theta_i(g)}X_{i+\bar g}$ with $\bar g=g\bmod 3$,
and all three relations $X_i^3=1$. [Equations (1), (2) and (9)](https://arxiv.org/pdf/2612.18299v1#page=2) · [Definition of $M_n$](https://arxiv.org/pdf/2612.18299v1#page=3)

The theorem settles this order-nine instance. The general kernel question in
Problem 7.1(b) remains open.

## ASSUMED-UNVERIFIED

Full forward-citation coverage remains unverified. [Issue #44366](https://github.com/the-omega-institute/trureturing/issues/44366)
