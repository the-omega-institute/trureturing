---
slug: miranda-neto-queiroz-trajano-question-2-3
bibkey: mirandanetoqueiroztrajano2026daonumbers
doi: 10.48550/arXiv.2612.03737
url: https://arxiv.org/pdf/2612.03737v1#page=4
triage: theorem
motivation_gids:
  - D5/S3/Factorization/DaoSubadditivity/Question23.question23
---

# Miranda-Neto–Queiroz–Trajano Question 2.3

## Problem

Let \((R,\mathfrak m)\) be a commutative Noetherian regular local ring of
Krull dimension two with infinite residue field. For every positive integer
\(s\) and every family of \(\mathfrak m\)-primary ideals \(I_1,\ldots,I_s\),
Question 2.3 asks whether
\[
d_{r\mathfrak m}\!\left(\prod_{i=1}^{s} I_i\right)
\leq \sum_{i=1}^{s}d_{r\mathfrak m}(I_i)
\qquad (r=1,2,3).
\]
The question inherits its ring and ideal assumptions from Proposition 2.1.
[Source, printed p. 4](https://arxiv.org/pdf/2612.03737v1#page=4) · [Preregistration #39215](https://github.com/the-omega-institute/trureturing/issues/39215)

| Source clause | Lean interpretation |
| --- | --- |
| Regular local ring of dimension two | `[IsRegularLocalRing R]` on a commutative ring and `hdim : ringKrullDim R = 2`. The class supplies local and Noetherian ring instances. |
| Infinite residue field | `[Infinite (ResidueField R)]`. |
| Finite nonempty family | A nonempty `Finset` of indices in any type and a function assigning an ideal to each index. |
| Every factor is maximal-ideal-primary | The radical of each factor in the index set equals `maximalIdeal R`. The product has the same radical. |
| The three Dao numbers | `Kind.mFull`, `Kind.full`, and `Kind.weaklyFull` select the three colon conditions. Each number is the least natural start of a tail on which the condition holds for every shift. |
| Sum of the thresholds | Summation over attached indices supplies the primary-ideal witness to each instance of `daoNumber`. |

## Motivation

Proposition 2.1 bounds the Dao number of a product by the number of factors
times their largest Dao number. The sum keeps the individual contributions
and is smaller when their thresholds differ.

## Gap

Bounding the least eventual exponent requires fullness at every exponent in
the proposed tail. The product of the factors shifted by their individual
thresholds establishes the first exponent. The excess exponent at any later
shift can all be assigned to one factor.

## Route

Rees saturation and Artin–Rees give an eventual $\mathfrak m$-full tail
for each input. For a general regular parameter, the principal images of
the primary ideals in the quotient give the product-colon identity.
The radical remains $\mathfrak m$ through all nonempty partial products.
For every exponent at least the sum of the individual thresholds, shift one
factor by its threshold plus the excess and the other factors by their
thresholds. Repeated product closure proves fullness at that exponent.
The equivalence of the three kinds of eventual tails transfers the bound.

## Falsifier

A nonempty finite family in the stated ring for which one of the three
product thresholds exceeds the sum of the individual thresholds would
refute the claim.

## Evidence

`DaoSubadditivity.question23` proves the inequality for all three kinds
and every finite nonempty index set satisfying the primary-ideal hypotheses.
[Lean endpoint](../D5/S3/Factorization/DaoSubadditivity/Question23.lean)

## Triage

- **Kernel-checked.** `DaoSubadditivity.mFull_mul` proves the binary
  product step under the regular-parameter quotient hypothesis.
  `DaoSubadditivity.parameterQuotients_of_regularLocal` supplies that
  hypothesis in dimension two.
- **Kernel-checked.** `DaoSubadditivity.tail_iff_kind` transfers the
  eventual fullness condition, and `DaoSubadditivity.question23`
  gives the sum bound for each kind.
- **Proved in prose.** The result implies the bound in Proposition 2.1
  because each summand is at most the largest summand. For a singleton
  family the product is its sole factor and the sum is its Dao number,
  so equality holds.
- **Open here.** Extensions to different ideals of shifts or beyond
  dimension two require an independent product-closure argument. The
  reduction-number and regularity bounds in the later sections concern
  additional hypotheses and invariants.

## ASSUMED-UNVERIFIED

Publication priority remains unverified beyond the search scope recorded in
the preregistration. [#39215](https://github.com/the-omega-institute/trureturing/issues/39215)
