---
slug: aval-djenabou-mcnamara-2023-full-binary-trees
bibkey: avaldjenaboumcnamara2023quasisymmetric
doi: 10.5802/alco.273
url: https://alco.centre-mersenne.org/articles/10.5802/alco.273/
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Coloring/BinaryTreeEnumerator.result
---

# Partition enumerators of marked full binary rooted trees

## Problem

Aval, Djenabou and McNamara single out full binary rooted trees in the third
bullet of Section 5.1, on journal page 611, as a special case of Conjecture 1.3.
Every vertex has zero or two upper covers. Given any two such labeled posets,
does agreement of every partition coefficient imply an order isomorphism
preserving which covers descend in label? [Journal §5.1](https://www.numdam.org/item/10.5802/alco.273.pdf#page=18)

## Motivation

The coefficient of a monomial counts assignments with the prescribed value
multiplicities. Reconstructing from these counts would recover both the
underlying order and the strict or weak condition on every cover.

## Gap

Theorem 4.4 of the source handles fair trees, whose sibling edges have the same
mark. The strict enumeration results of Hasebe–Tsujie and Zhou cover trees with
all edges strict. A full binary parent can have one strict child and one weak
child, so those cases leave the mixed branch factorization to establish.
[Source Theorem 4.4](https://arxiv.org/html/2201.11763v3#S4.SS1) ·
[Strict reconstruction](https://arxiv.org/abs/2008.00424v2)

## Route

Adjoin a new first variable. Every assignment using it uses it at the root.
Its remaining values are independent between the child branches. A weak child
can use the first variable. A strict child uses the variables after it.

At a mixed root, complement all markings if needed so that the strict child
has at least as many vertices as the weak child. The strict child's prime
enumerator then divides the first-variable leading coefficient exactly once.
Reduction modulo this prime turns the polynomial into a nonzero scalar. Two
factors of positive degree in the first variable would both have leading
coefficients divisible by the same prime. This proves irreducibility at the
mixed root. For a strict root with two strict children the first-variable
degree is one, and complementing the marks also handles two weak children.

The homogeneous factors stabilize on sufficiently large initial alphabets.
The child products then identify the two factors and their marks up to
permutation and scalar. A coefficient equal to one removes the scalar
ambiguity, and induction glues the two recovered isomorphisms.

## Falsifier

A pair of marked full binary rooted orders with identical coefficients at
every finitely supported exponent profile and no marking-preserving order
isomorphism would falsify the assertion.

## Evidence

- The original proposition includes singleton trees and mixed markings.
  [Lean4Human F2A9](https://lean4human.org/problems/L4H-20261215-130006-F2A9-PartitionEnumeratorsDistinguishLabeledBinaryTrees)
- The declaration `BinaryTreeEnumerator.result` uses the original finite
  fiber counts with values indexed from zero.
- The exact topic correspondence and independent checks are tracked in
  [issue #44598](https://github.com/the-omega-institute/trureturing/issues/44598).

## Triage

### What the settlement shows

The theorem settles the full binary restriction with arbitrary cover markings.
The decisive step is irreducibility at a mixed root using the larger strict
branch after complementing the marks. Root arity beyond two is outside the
formal statement. The general Conjecture 1.3 remains open here, along with
the questions on using less coefficient information in Section 5.3.

## ASSUMED-UNVERIFIED

Priority for the exact mixed-mark full binary result remains undetermined
beyond the cited sources and the inspected repository records.
