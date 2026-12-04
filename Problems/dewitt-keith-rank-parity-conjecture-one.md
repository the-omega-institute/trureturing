---
slug: dewitt-keith-rank-parity-conjecture-one
bibkey: dewittkeith2025twosizes
doi: 10.48550/arXiv.2507.13566
url: https://arxiv.org/abs/2507.13566v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Partitions/DeWittKeith/ConjectureOne.conjectureOne
---

# DeWitt–Keith Conjecture 1

## Problem

DeWitt and Keith, arXiv:2507.13566v1, Section 5, page 8:

> Conjecture 1. For λ = (λ₁ᵐ¹, λ₂ᵐ²), let rk(λ) be Dyson’s rank and let rk₂(λ) = λ₁ + λ₂ − 2m₁ − m₂. Then it holds for (A, B) ∈ {(16, 14), (36, 30), (72, 42), (196, 70), (252, 114)} that the numbers of partitions of An + B into two part sizes with rk₂(λ) odd, or even, are both divisible by 4. For Dyson’s rank the same claim holds except for 16n + 14.

In the source's decreasing size convention, write a > b > 0 and m,k > 0, with weight am+bk. The two ranks are a-m-k and a+b-2m-k. Each parity is the integer remainder modulo two. The parameter n ranges over all natural numbers.

## Motivation

The conjecture refines Keith’s unrefined congruences in Theorems 1 and 5 of arXiv:1502.00366v4 into parity classes.

## Gap

The source conjecture and the literature screen are recorded in preregistration [#39495](https://github.com/the-omega-institute/trureturing/issues/39495). The checked author records, arXiv source, journal abstract, and citing paper did not provide a settlement.

## Route

Conjugation pairs the proposed-even classes and size doubling identifies the OEOE class with distinguished EOOE and OEEO classes. The all-odd size–multiplicity swap reduces its parity to the unequal factor pairs of half the weight. The four odd-prime factor cases give divisor-count and divisor-sum divisibility. Lemma 9 supplies the exact difference of the two even rank counts. Positive representations by x²+2y² control the total count, with residue obstructions at 16n+14 and 196n+70 and exact doubling under multiplication by three at the remaining weights. Subtracting each even class from the total gives the odd class.

## Falsifier

A covered rank parity count with nonzero remainder modulo four for any natural n would refute the claim.

## Evidence

The Lean theorem `D5/S3/Combinatorics/Partitions/DeWittKeith/ConjectureOne.conjectureOne` proves the exact numbered claim by the universal count identities.

## Triage

Tier 1, external named conjecture. Admission basis for the result is open-problem-resolution, preregistered in issue 39495. The final application consumes the general count identities and five total congruences. All results are universally quantified, with finite residue checks internal to the proofs. The subsequent residue-zero observation remains a separate question.

## ASSUMED-UNVERIFIED

The 2026 journal version's full Section 5 and exhaustive citation-index availability were outside the verified public text scope.
