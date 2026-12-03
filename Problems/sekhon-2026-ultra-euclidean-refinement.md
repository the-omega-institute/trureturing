---
slug: sekhon-2026-ultra-euclidean-refinement
bibkey: sekhon2026euclidean
doi: 10.48550/arXiv.2604.24399
url: https://arxiv.org/abs/2604.24399v2
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Algebra/SekhonUltraEuclideanRefutation.result
---

# Ultra-Euclidean refinement

## Problem

Senan Sekhon, arXiv:2604.24399v2, §5, printed p. 6, conjectures “If f is ultra-Euclidean on R, so is f̃.” Definitions 2.1, 2.5 and 2.8 specify the complete implication. [Versioned conjecture](https://arxiv.org/pdf/2604.24399v2#page=6) · [Exact target #38457](https://github.com/the-omega-institute/trureturing/issues/38457)

| Source clause | Lean counterpart |
| --- | --- |
| integral domain R | `R : Type`, `[CommRing R]`, `[IsDomain R]` |
| f on R without zero, natural values | `f : Nonzero R → ℕ` |
| all dividends and nonzero divisors | `Euclidean f` |
| max inequality for nonzero a, b and a+b | `MaxInequality f` |
| both conditions | `UltraEuclidean f` |
| minimum over all nonzero multipliers | `refinement f` using `Nat.find` and the attained least-value proof |
| universal implication | `claim : Prop` at universe zero |
| literal refutation | `result : ¬ claim` |

The universe-zero carrier includes the infinite Laurent polynomial ring used below.

## Motivation

Rogers refinement preserves Euclidean division and adds multiplicative monotonicity. The max inequality is sensitive to which elements have small values after independent multiplication by units.

## Gap

Independent multipliers attaining the refined values of two summands need not produce a common window for their sum.

## Route

Let R = F₂[t,t⁻¹]. Put Iₙ = [−⌊n/2⌋, ⌈n/2⌉] ∩ ℤ and define f(a) as the least n such that the support of a lies in Iₙ. Every finite support fits some Iₙ, and the intervals are nested. Support of a sum lies in the union, establishing the max inequality whenever the three arguments are nonzero.

For any nonzero b, shift its least exponent m to zero. The resulting ordinary polynomial g = t⁻ᵐb is monic, has constant coefficient one, and has degree d ≤ f(b). In R/(b), the identity g = 1 + t·g.divX gives t⁻¹ = −g.divX. Thus every Laurent polynomial has an ordinary polynomial representative in this quotient. Let n = d−1 in natural arithmetic, L = −⌊n/2⌋, and take a polynomial representative p of t⁻ᴸa. Divide p by g using monic polynomial division. The ordinary remainder s is zero for g = 1, and otherwise has degree below d unless it is zero. The Laurent remainder r = tᴸs represents a modulo (b), so a = qb + r for some q in R. A nonzero r lies in Iₙ and satisfies f(r) ≤ d−1 < f(b).

The original function has value zero precisely at one. Its exact refinement f̃(a) = min{f(ac) | c ≠ 0} is attained by well-ordering. Multipliers 1 and t⁻¹ give f̃(1) = f̃(t) = 0. Evaluation t = 1 maps 1+t to zero, so no multiple of 1+t equals one. Since f(1+t) = 1 and the multiplier one is permitted, f̃(1+t) = 1. Therefore the max inequality fails for the refinement.

## Falsifier

Omitting negative exponents, excluding a nonzero multiplier, sampling a finite ring, or restricting dividend/divisor pairs would change the target. The least-window and quotient proofs cover the full ring and every qualifying pair. A prior exact settlement would affect the external-open-problem admission basis.

## Evidence

The v2 PDF has SHA-256 ca4f50bd6db1c8672b5409d87c4ad48327438e533b115b2d2349d2f4c008d101. The original preregistration records a targeted arXiv and repository search with no exact settlement found. The Lean endpoint uses actual Mathlib Laurent polynomials, their support, quotient by a principal ideal, monic polynomial division, and evaluation. The exact least window is exposed by `windowValue_isLeast`. The literal refutation is `D5/S0/Certificates/Algebra/SekhonUltraEuclideanRefutation.result`.

## Triage

### What the settlement shows

Proved by the designated result, the actual ultra-Euclidean support-window function on F₂[t,t⁻¹] fails the max inequality after refinement even though its underlying ring is a domain. The proof establishes all division pairs and the attained minimum over the entire nonzero multiplier domain. The values 0, 0 and 1 arise from independent inverse-unit multiplication and the evaluation obstruction at t = 1.

The source's Proposition 2.6 still gives strong Euclideanity of the refinement. Corollary 2.7 gives a surviving special case of §5 when the original function is already strongly Euclidean, since then refinement fixes it. The proposed corollary in §5 cannot follow through the conjectured implication. The published Theorem 4.4 has its own hypotheses and is unaffected by this refutation.

## ASSUMED-UNVERIFIED

Worldwide priority and exhaustive later-literature coverage remain unverified.
