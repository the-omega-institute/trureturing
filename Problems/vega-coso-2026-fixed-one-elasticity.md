---
slug: vega-coso-2026-fixed-one-elasticity
bibkey: vegacoso2026spectraldualityskeletons
doi: 10.48550/arXiv.2610.23684
url: https://arxiv.org/abs/2610.23684v2
triage: theorem
motivation_gids:
  - D5/S3/Factorization/VegaCoso/Elasticity.two_atomic_factorizations_real
---

# Infinite elasticity with one fixed point

## Problem

Juan Antonio Vega Coso, *The semiring of spectral duality skeletons: cancellation, characters and factorization*, arXiv:2610.23684v2, §7 item 3, p. 33, asks the following.

> The submonoid f = 1. It is not half-factorial (Theorem 4.22). Is its elasticity finite?

The question concerns the reduced multiplicative monoid with exactly one fixed point. For every real bound $R$, there is an element with factorizations into atoms of lengths $2$ and $L>2R$. [Version 2](https://arxiv.org/pdf/2610.23684v2) · [Preregistration #38112](https://github.com/the-omega-institute/trureturing/issues/38112)

## Motivation

Theorem 4.18 obtains unbounded elasticity of the full reduced monoid through erasure of fixed points. At fixed count one, multiplicativity of fixed count prevents this mechanism. Theorem 4.22 supplies unequal lengths and leaves open whether their ratio can grow without bound.

## Gap

The bounded literature screen in #38112 found no settlement in the inspected sources. Campanini and Facchini record the full infinite elasticity of ordinary polynomials with nonnegative integer coefficients and attribute that result to Cesarz, Chapman, McAdam and Schaeffer, Theorem 2.3. The coefficient construction here also needs symmetry, odd augmentation and atomhood against every eligible real-exponent factor. [Preregistration #38112](https://github.com/the-omega-institute/trureturing/issues/38112) · [Campanini and Facchini, version 1](https://arxiv.org/abs/2504.12145v1)

Gotti and Polo’s Proposition 6.8 adapts Cesarz–Chapman–McAdam–Schaeffer’s Theorem 2.3. Their ordinary polynomial construction uses the signed quadratic, a least feasible power, and a two-length product identity. The fixed-count-one construction uses a reciprocal base, symmetric Laurent polynomials, tips with odd augmentation, a lower bound on the first feasible power, and an atomhood proof covering arbitrary real exponents. The inspected literature supplied no prior settlement of this exact question. [Gotti–Polo, Proposition 6.8](https://arxiv.org/pdf/2203.11478) · [Cesarz et al., Theorem 2.3](https://doi.org/10.1515/9783110213188.89)

## Route

Put $Y=X+X^{-1}$, and for even $n\ge2$ let $B_n=nY+n^2+1$, $V=Y-1$, $T=Y+1$, and $T_2=Y^2-1$. Thus $T_2=1+X^2+X^{-2}$. Let $k_n$ be the least exponent making $B_n^{k_n}V$ coefficientwise nonnegative.

In ordinary polynomial coordinates, $X B_n=(X+n)(nX+1)$ and $XV=X^2-X+1$. The coefficients of $(X+n)^n$ decrease after their first equality. This proves feasibility at $n$, including the constant and linear coefficients of the shifted product. For $c_j=[X^j]B_n^k$, the derivative of the shifted base power gives
$$
(n^2+1)c_1+n(k+2)c_2=nkc_0.
$$
Feasibility gives $2c_1\ge c_0>0$, yielding $n^2+1\le 2nk$. In particular $\lfloor n/2\rfloor+1\le k_n\le n$.

The positive coefficient at zero in each eligible factor makes the support of each factor a subset of the product support. This gives integer support for both factors of an integer-supported product. Symmetry then represents them uniquely in $\mathbb Z[Y]$. The polynomials $nY+n^2+1$ and $Y-1$ are prime in those coordinates. Positivity at $Y=2$ fixes the unit sign. A factorization of $B_n^{k_n}V$ therefore puts $V$ and a power $B_n^a$ in one factor, with the complementary base power in the other. Feasibility forces $a\ge k_n$, so the complementary factor is the unit. The same prime-power classification gives atomhood of $B_n$. Both $T$ and $T_2$ are atoms of augmentation $3$.

All four atoms have symmetric nonnegative integer coefficients and odd augmentation. The identity $(B_n^{k_n}V)T=B_n^{k_n}T_2$ yields lengths $2$ and $k_n+1$. For any natural bound $N$, use $n=4(N+1)$. For a real bound $R$, take a natural $N>R$.

## Falsifier

The route requires the support restriction to hold for an arbitrary pair of eligible factors, the least-exponent bounds, and the exact products of the two lists of atoms. The compiled theorem checks the two products, both atomhood predicates, and the strict length inequality for every real bound.

## Evidence

The Lean declaration in `D5/S3/Factorization/VegaCoso/Elasticity.lean` has the following type.

```lean
VegaCoso.two_atomic_factorizations_real (R : ℝ) :
    ∃ p : VegaCoso.FixedOne, ∃ shorter longer : List VegaCoso.FixedOne,
      (∀ a ∈ shorter, Irreducible a) ∧
      (∀ a ∈ longer, Irreducible a) ∧
      shorter.prod = p ∧ longer.prod = p ∧
      shorter.length = 2 ∧ 2 * R < (longer.length : ℝ)
```

| Version 2 | Lean carrier and mathematical transport |
| --- | --- |
| §2.2 and Definition 2.4 use a finite sum $P=\sum_t c_t X^t$, with $t\in\mathbb R$, $c_t\in\mathbb N$, and $c_{-t}=c_t$. | `RealSum = AddMonoidAlgebra ℕ ℝ` uses finitely supported coefficients with multiplication by convolution. `Symmetric` imposes coefficient equality for each real $t$. |
| Theorem 2.6 and Remark 2.7 give componentwise multiplication and pass to the reduced carrier by dropping the degree. | Proposition 4.21 sends $(P,1)\mapsto P$ with inverse $P\mapsto(P,1)$. In Lean, `FixedOne` consists exactly of the symmetric $P$ with odd `augmentation P`. `augmentation_eq_sum` identifies augmentation with $P(1)$. `augmentation_eq_center_add_twice` shows odd $P(1)$ is equivalent to a positive odd central coefficient, the condition on $P$ for fixed count one. Odd augmentation also excludes zero. |
| Proposition 4.21 gives divisor closure by $f_A f_B=1$. The reduced identity is $(1,1)$. | `isUnit_fixedOne_iff` identifies the sole unit as $1$. `Irreducible` asserts that an entry is a nonunit and that every product decomposition in `FixedOne` has a unit factor. Divisor closure also makes this the irreducibility test in the full reduced monoid for elements with fixed count one. |
| §§4.1 and 4.6 use lengths of factorizations into irreducibles and the ratio of the maximum to the minimum length. | The map preserves products, units, atoms and list lengths. Length sets of these witnesses are nonempty and bounded by Proposition 4.1 and divisor closure. Directly, each nonunit has augmentation at least $3$, so a factorization of length $\ell$ has augmentation at least $3^\ell$. The two-atom product has augmentation at least $9$, so it is a nonunit and the minimum length is positive. For this element, the minimum is at most $2$ and the maximum at least $L$, giving elasticity at least $L/2>R$. |

The compiled result is on `FixedOne`. The published monoid isomorphism and the maximum-to-minimum comparison supply the mathematical transport to the source question. The endpoint's axiom closure consists of `Classical.choice`, `Quot.sound` and `propext`.

## Triage

- **Proved via mathematical transport.** Elasticity is infinite in the one-fixed-point reduced skeleton monoid via the transport in Evidence.
- **Corollary by exponent relabeling.** The same construction applies to an exponent lattice $t\mathbb Z$ for any $t>0$ by relabeling exponents by multiplication by $t$. This relabeling is a monoid isomorphism of the full real-exponent carrier and hence preserves atomhood against all eligible factors.
- **Proved.** The least-exponent argument isolates growth of the longer length between $\lfloor n/2\rfloor+2$ and $n+1$ for the chosen even parameter.
- **Open in this dossier.** The full length sets of these witnesses, and the length-set questions in §7 item 4, are outside the settlement.

## ASSUMED-UNVERIFIED

The literature screen is bounded by the sources listed in Gap. The paper's monoid isomorphism and its transport to the numerical elasticity definition are used as mathematical correspondence outside the compiled Lean declaration.
