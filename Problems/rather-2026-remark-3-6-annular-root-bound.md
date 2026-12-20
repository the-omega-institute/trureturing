---
slug: rather-2026-remark-3-6-annular-root-bound
bibkey: rather2026zerodivisor
doi: 10.48550/arXiv.2606.04789
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/ZeroDivisor/RatherProblemOne.rather_problem_one
---

# Rather’s Remark 3.6 on annular root bounds

## Problem

Bilal Ahmad Rather poses the annular extension in Remark 3.6 on printed p. 13
of *Combinatorial and analytic aspects of independence polynomials of zero
divisor graphs*, arXiv:2606.04789v2.

> Theorem 3.5 holds for every h ≥ 2. The annular bound of Theorem 3.3 and
> the log-concavity result of Theorem 3.2 remain valid only for h = 2. The general
> formula alone does not establish these two assertions for all h, and the
> corresponding questions for h ≥ 3 remain open here.

For primes $p<q$ and every integer $h\ge3$, let
$G=\Gamma(\mathbb{Z}/(p^hq)\mathbb{Z})$. Its vertices are the nonzero residues
with a nonzero annihilator. Two distinct vertices are adjacent precisely when
their product is zero. For every complex root $x\ne-1$ of the independence
polynomial on the full vertex set, is $1/2<|1+x|<2$?
[Versioned source](https://arxiv.org/pdf/2606.04789v2#page=13) · [Preregistration #45083](https://github.com/the-omega-institute/trureturing/issues/45083)

## Motivation

The squarefree three-prime theorem counts independent subsets of the native
zero-divisor graph. With a prime power, valuation thresholds control the
compatible fibers and change the exponents in the polynomial.
[Three-prime result](../Blueprint/D5/S3/Combinatorics/Graph/ZeroDivisor/RatherProblemOne.md)

## Gap

Theorem 3.3 establishes the annulus for $h=2$. Theorems 3.4 and 3.5 supply
the general sparse formula and the multiplicity at $-1$. The bounded
preregistration screen located no resolution of the annular extension at
$h\ge3$ in the inspected sources. [Library note](../Library/ArithUnits/rather2026zerodivisor.md)

## Route

Count the independent sets by the greatest selected $q$-divisible valuation
layer, together with the sets avoiding all such layers. Set $y=1+x$.
On $0<|y|\le1/2$, factor out the least power and compare the last clique term
with the remainder. On $|y|\ge2$, divide by the greatest power. The indexed
family consisting of the term that avoids all $q$-divisible layers followed by
the positive parts of the low layers in valuation-layer order has even
exponents. Strictly decreasing successive differences give exponent
multiplicity at most two within this family. Bound the negative low-layer
terms by their exponent gaps and the separate clique terms by their gaps and
weights. Direct estimates cover $p=2$ with $h=3$ or $4$.

## Falsifier

A pair of primes $p<q$, an integer $h\ge3$ and a complex root $x\ne-1$
in either closed forbidden region would refute the annular claim.

## Evidence

| Source clause | Lean counterpart |
| --- | --- |
| Primes $p<q$ and $h\ge3$ | `p q h`, prime proofs and inequalities `p < q`, `3 ≤ h` |
| Original residue graph | `Support.graph (ZMod (p ^ h * q))` on `Support.Vertex` |
| Complex root on the full vertex set | `graphEval p q h x = 0` evaluates the integer `independencePolynomial` on `Finset.univ` |
| Exception and strict bounds | `x ≠ -1`, `(1 / 2 : ℝ) < ‖1 + x‖` and `‖1 + x‖ < 2` |

The proof derives the polynomial identity on the native graph and applies
both nonvanishing theorems to the same shifted root.
[Annular theorem](../Blueprint/D5/S3/Combinatorics/Graph/ZeroDivisor/RatherAnnulus.md)

## Triage

The annular clause is proved for every pair of primes $p<q$ and every
$h\ge3$. Setting $y=1+x$ transfers a native graph root to the sparse
valuation-layer expression. At $0<|y|\le1/2$, the last clique-layer term
dominates the remainder after factoring out the least power of $y$.
At $|y|\ge2$, the leading terms dominate after division by the greatest
power of $y$, using parity, exponent multiplicity and gap bounds, with
direct estimates for $p=2$ and $h=3,4$. These strict nonvanishing estimates
exclude both boundary circles and leave all roots with $x\ne-1$ in the open
annulus.

The coefficient log-concavity question in Remark 3.6 for $h\ge3$ remains open.

## ASSUMED-UNVERIFIED

Publication priority beyond the bounded preregistration screen remains unverified.
