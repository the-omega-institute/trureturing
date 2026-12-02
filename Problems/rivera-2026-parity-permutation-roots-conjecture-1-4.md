---
slug: rivera-2026-parity-permutation-roots-conjecture-1-4
bibkey: rivera2026parity
doi: 10.48550/arXiv.2611.38356
url: https://arxiv.org/html/2611.38356v1#S1.Thmtheorem4
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permutation/RiveraSignedPermutationRoots.result
---

# Divisibility from the parity of permutation roots

## Problem

Luis Manuel Rivera, *On the parity of kth roots of permutations*, arXiv:2611.38356v1, Section 1.2, Conjecture 1.4 states:

> If $k$ is even, $c\geq 2$ and $T_k(c)=0$, then $c(c-1)\mid k$.

The paper takes $k$ to be a positive integer. The signed sum $T_k(c)$ is the number of even permutations whose $k$th power is the identity minus the number of odd ones. The Lean definition `signedRoots k c` sums the integer signs over exactly this subset of `Equiv.Perm (Fin c)`. The theorem retains positive even $k$, natural $c\geq 2$, and the ordinary natural-number divisibility conclusion. [Conjecture 1.4](https://arxiv.org/html/2611.38356v1#S1.Thmtheorem4)

## Motivation

Cycle lengths of a $k$th root of the identity must divide $k$, and a cycle of length $i$ contributes sign $(-1)^{i-1}$. The signed cycle index therefore relates cancellation in the permutation sum to vanishing of a formal exponential coefficient. [Section 2.3](https://arxiv.org/html/2611.38356v1#S2.SS3)

## Gap

Corollary 1.3 proves divisibility by the radical of $c(c-1)$. Proposition 1.5 proves full divisibility for $2\leq c\leq40$. The unrestricted problem requires controlling the multiplicity of each prime divisor. The preregistration records the scoped literature search. [Issue #38190](https://github.com/the-omega-institute/trureturing/issues/38190)

## Route

At a prime $p$, let $h=p^{v_p(k)+1}$. Replacing the cycle-length divisibility test by a test on the prime-to-$p$ part gives a series with locally integral exponential. The two logarithms agree outside multiples of $h$. Rescale the correction supported on those multiples, then expand factorial-weighted coefficients and reduce them modulo $p$. At degree $hq+r$ with $r=0,1$, the reduction of the coefficient multiplied by $h^q q!$ is $(-1)^{hq}$, so that coefficient cannot vanish. Thus vanishing implies $h\nmid c$ and $h\nmid c-1$. These inequalities at each prime, with coprimality of the consecutive numbers, give $c(c-1)\mid k$. The proof uses the local Dieudonne–Dwork criterion and proves the factorial-weighted congruence directly. [Krattenthaler–Müller, Section 2](https://arxiv.org/html/1412.7014v2#Thmtheorem2)

## Falsifier

A positive even $k$ and $c\geq2$ with equally many even and odd $k$th roots of the identity and $c(c-1)\nmid k$ would refute the conjecture.

## Evidence

`D5/S3/Combinatorics/Permutation/RiveraSignedPermutationRoots.result` proves the quantified implication. The cycle-index identity groups the permutation sum by cycle partitions with fixed points included and applies Mathlib's cycle-type cardinality formula. The factorial-weighted coefficient argument uses the local form of `DoldExponentialIntegrality`.

## Triage

**Proved in Lean.** The divisibility of the whole product holds for every positive even $k$ and every $c\geq2$ with vanishing signed sum. The proof also gives the nonvanishing of the signed-series coefficient in residues zero and one modulo $p^{v_p(k)+1}$.

## ASSUMED-UNVERIFIED

Worldwide priority and literature completeness remain unverified.
