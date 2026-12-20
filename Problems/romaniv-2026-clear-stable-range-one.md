---
slug: romaniv-2026-clear-stable-range-one
bibkey: romaniv2026clearrings
doi: 10.48550/arXiv.2612.09557
url: https://arxiv.org/abs/2612.09557v1
triage: theorem
motivation_gids:
  - D5/S3/Factorization/RomanivClear/Question24.result
---

# Romaniv’s clear rings of stable range one

## Problem

Romaniv’s Question 2.4 asks “Does every commutative clear ring \(R\) of stable range one satisfy \(\mathrm{ursr}(R)=1\)?” The paper works with unital rings with \(1\ne0\). [Versioned question, p. 5](https://arxiv.org/pdf/2612.09557v1#page=5) · [Preregistration #45914](https://github.com/the-omega-institute/trureturing/issues/45914)

| Source clause | Lean counterpart |
| --- | --- |
| Nonzero commutative ring with identity | \(R\) in `Type 0` with `CommRing R` and `Nontrivial R` |
| Unit-regular element | `UnitRegular` requires a unit \(v\) with \(x=xvx\) |
| Clear ring | `Clear` expresses a unit-regular summand and a unit summand for each ring element |
| Stable range one | `StableRangeOne` requires a multiplier \(t\) giving a unit \(c+dt\) for every `IsCoprime c d` |
| Unit-regular stable range one | `UnitRegularStableRangeOne` adds `UnitRegular t` to that multiplier |
| Negative answer with a stronger witness | `result : ¬ claim`, proved using `counterexample` with `Countable`, `IsDomain`, `TwoGood` and an explicit obstructing pair |

## Motivation

Theorem 2.1 gives a 2-good ring of continuous functions on an interval that fails ordinary stable range one. Theorem 2.2 gives an affirmative conclusion for commutative semilocal clear rings. Question 2.4 tests whether clearness and ordinary stable range one suffice together. [Romaniv, pp. 3–5](https://arxiv.org/pdf/2612.09557v1#page=3)

## Gap

A counterexample needs ordinary stable range one throughout the ring while excluding every unit-regular multiplier for one comaximal pair. Showing failure for unit multipliers alone leaves the zero multiplier to check.

## Route

Begin with \(\mathbb Q[X]\) and the comaximal nonunits \(a=X\), \(b=X^2+1\). The coefficient of \(X^2\) excludes a unit solution to \(a+bU=V\). At a stage with a comaximal pair \(c,d\) and \(d\ne0\), adjoining \(T\) and inverting the prime polynomial \(c+dT\) makes \(T\) a unitizer. When \(d=0\), \(c\) is already a unit. At a stage with an element \(c\), inverting \(T(T-c)\) makes \(T\) and \(-(T-c)\) units whose sum is \(c\).

For the prime localization, divisors of powers are associated to powers. Clearing denominators and comparing powers gives an equation in the old coefficients or contradicts the obstruction. For the monic localization, unit numerators have unit leading coefficients. Comparison at the largest degree rules out an obstruction equation upstairs. Both extensions reflect units on constants and preserve the Bézout relation.

Enumerate elements and comaximal pairs at each countable UFD stage. Pair the stage number with the index within its enumeration and transport tasks to the stage that services them. The direct limit of the injective system is a countable domain. Finitely many representatives, including coefficients of a Bézout identity or witnesses of invertibility, can be aligned in one stage. This gives 2-goodness and ordinary stable range one in the limit and preserves the obstructing pair.

In a domain every nonzero unit-regular element is a unit by cancellation. The zero multiplier also fails because the marked first entry is a nonunit.

## Falsifier

A localized unit equation for the marked pair, a missed element or Bézout task, or a limit equation that fails to reflect to a common stage would invalidate the argument. An earlier proof of the same separation would change the assessment of publication priority.

## Evidence

Wang–Ren, Proposition 2.8, proves that unit stable range one implies 2-goodness. Călugăreanu, Lemma 2 and the discussion following it, gives the implication for individual elements and exhibits a 2-good matrix lacking ordinary stable range one. These results leave the requested ring-wide separation open. [Wang–Ren, p. 1713](https://www.koreascience.or.kr/article/JAKO201330251812990.pdf#page=3) · [Călugăreanu, pp. 2–3](https://arxiv.org/pdf/2104.03994#page=2)

Khurana–Mittal, Construction 2.2, forces ordinary stable range one by inverting primitive linear polynomials. Their Corollary 2.3 gives a domain in which every unit has zero derivative in the original variables, so the original variable \(x\) is a nonunit and cannot be a sum of two units. Bisht’s Example 3.1 supplies a local domain with ordinary stable range one and no unit stable range one. Its locality supplies a unit-regular multiplier for each comaximal pair, using 0 when the first entry is a unit and 1 otherwise. [Khurana–Mittal, p. 3](https://arxiv.org/pdf/2612.21484v1#page=3) · [Bisht, pp. 39–41](https://journals.yu.edu.jo/jjms/Issues/Vol15No12022PDF/3.pdf#page=7)

The checked sources supplied no earlier construction meeting all three conditions. The full text of Goodearl–Menal was unavailable. [Preregistration #45914](https://github.com/the-omega-institute/trureturing/issues/45914) · [Goodearl–Menal](https://doi.org/10.1016/0022-4049(88)90034-5)

## Triage

**Proved.** The countable commutative domain is 2-good, hence clear, and has Bass stable range one. Its comaximal pair precludes unit-regular stable range one.

## ASSUMED-UNVERIFIED

Worldwide priority and literature outside the bounded screen are unverified.
