---
slug: zeckendorf-polynomial-maximum-order-complexity
bibkey: jametpopolistoll2021maximum
doi: 10.48550/arXiv.2106.09959
triage: window
motivation_gids:
  - D5/S0/Conventions/WDigits
  - D5/S1/Digit/Raw
  - D5/S1/Digit/Carry
  - D5/S1/Digit/Normalize
  - D5/S1/Scale/Fibonacci
  - D5/S1/Words/GoldenSubstFixed
  - D5/S1/Words/Complexity/MorseHedlund
  - D5/S1/Words/Complexity/MechanicalComplexityCharacterization
---

# Maximum order complexity along polynomial Zeckendorf subsequences

## Problem

Let \(s_Z(n)\) count the occupied Fibonacci indices in the canonical Zeckendorf expansion, where indices start at two. Write \(S_{Z,P}(n)=s_Z(P(n))\bmod 2\).

> The sequence \(\mathcal S_Z\) along polynomial subsequences, denoted by \(\mathcal S_{Z,P}\) for a polynomial \(P\) of degree \(d\geq2\), verifies \(M(\mathcal S_{Z,P},N)\asymp N^{1/(2d)}\), i.e. there are \(c,C>0\) such as for all \(N\) large enough we have \(cN^{1/(2d)}\leq M(\mathcal S_{Z,P},N)\leq CN^{1/(2d)}\).

This is Conjecture 3 on p. 18 of arXiv v1 and Conjecture 3.3 in the journal version. For \(N\geq2\), Definition 1 takes the least positive \(m\) for which one polynomial over \(\mathbb F_2\) recovers the successor for every contiguous history starting at \(i\) with \(i+m<N\). If the first \(N-1\) bits are constant, the value is \(0\) when the last bit agrees and \(N-1\) when it differs. [arXiv v1](https://arxiv.org/pdf/2106.09959v1#page=18) · [Journal article](https://doi.org/10.1007/s12095-021-00507-w)

The Lean claim quantifies over every \(P\in\mathbb Z[X]\) of degree \(d\geq2\) satisfying \(P(\mathbb N_0)\subseteq\mathbb N_0\). For each such \(P\) it asserts the existence of positive real \(c,C\) and a natural threshold \(N_0\) such that both inequalities hold for every natural \(N\geq N_0\). The monic polynomial \(X^2\) also meets the narrower polynomial hypotheses of the paper's lower-bound theorem.

## Motivation

Theorem 2 of the preprint (Theorem 1.2 in the journal) gives a lower bound at exponent \(1/(2d)\) for monic integer polynomials preserving the naturals. The conjecture would make that exponent sharp. The square subsequence already tests the proposed upper bound at \(d=2\). [Jamet–Popoli–Stoll](https://doi.org/10.1007/s12095-021-00507-w)

## Gap

Theorem 2 leaves the upper estimate open. For squares the refutation uses an agreement interval long enough to exceed every constant multiple of \(N^{1/4}\).

## Route

For every even \(a\geq8\), compare the words beginning at \(L_{3a+2}\) and \(L_{3a+6}\). The low, middle and high parts of each square occupy separated Fibonacci indices at every offset below \(F_a\). The canonical middle pattern translates with its Lucas center. At offset \(L_a\) a carry gives canonical supports of sizes nine and ten. The first different successor therefore follows two equal histories of length at least \(F_a\). Their suffixes obstruct all shorter feedback lengths as well. Choosing an even \(a\) with \(L_{3a+6}+L_a+1\leq N<L_{3a+12}+L_{a+2}+1\) gives the cube-root bound for each prefix in range. [Stoll, Proposition 2.5](https://hal.science/hal-01278548/document)

## Falsifier

Write \(K=5^{-1/3}\varphi^{-6}\) for \(\varphi=(1+\sqrt5)/2\). For every proposed \(C>0\) and threshold \(N_0\), take an integer \(N\geq\max\{N_0,L_{30}+L_8+1\}\) with \(N>(C/K)^{12}\). The square-word lower bound gives \(M(S_{Z,X^2},N)>K N^{1/3}>C N^{1/4}\).

## Evidence

- The lower bound is kernel-checked in D5/S1/Digit/QuadraticZeckendorfComplexityRefutation.square_complexity_lower.
- The closed negation of the two-sided assertion is kernel-checked in D5/S1/Digit/QuadraticZeckendorfComplexityRefutation.result.
- The published Lucas-center construction and downstream literature are discussed in the bibliography entry. [Literature note](../Library/Words/jametpopolistoll2021maximum.md) · [Issue #40245](https://github.com/the-omega-institute/trureturing/issues/40245)

### Formal settlement

Conjecture 3 is refuted by the monic polynomial \(P=X^2\). The frozen theorem proves the negation of the assertion that every admissible polynomial admits positive lower and upper constants and a threshold beyond which both bounds hold. For the square word, the cube-root lower bound contradicts every proposed eventual fourth-root upper bound.

- Refutation theorem `D5/S1/Digit/QuadraticZeckendorfComplexityRefutation.result`
- Declaration statement ID `sha256:38fae4b38889d2192ac341478ee15cb7fbc0a2092c526ba15beeecc3612136c9`
- Frozen module statement ID `sha256:df087613c6f94a88eb3693cbbccde8845c9a94856c6d76d025d554452d9c2a38`

## Triage

Tier 1. The paper states the conjecture in 2021, and the literature examined includes the journal article, Shallit's analysis of the unthinned word, Popoli's thesis and bounded citation and title searches.

### What the settlement shows

- **Proved in Lean.** For every \(N\geq L_{30}+L_8+1=1{,}860{,}546\), the two equal histories with different successors force \(M(S_{Z,X^2},N)>5^{-1/3}\varphi^{-6}N^{1/3}\). The kernel-checked bound is D5/S1/Digit/QuadraticZeckendorfComplexityRefutation.square_complexity_lower.
- **Proved in Lean.** The cube-root growth violates every proposed eventual fourth-root upper bound. D5/S1/Digit/QuadraticZeckendorfComplexityRefutation.result gives the negation of Conjecture 3.
- **Proved in the source.** The lower bound at exponent \(1/(2d)\) for the paper's monic polynomial class still holds by Theorem 2. The general lower-bound theorem also holds for squares, where the stronger cube-root estimate rules out sharpness at \(1/4\). [Jamet–Popoli–Stoll](https://doi.org/10.1007/s12095-021-00507-w)
- **Open here.** The argument leaves the matching upper bound at exponent \(1/3\) for squares, the sharp exponent for cubes and higher degrees, and the other conjectures in the paper outside its settlement.

## ASSUMED-UNVERIFIED

Priority beyond the examined literature is unverified. The printed conjecture abbreviates the coefficient domain. The square witness is inside both the natural-preserving integer domain and the monic domain of Theorem 2.
