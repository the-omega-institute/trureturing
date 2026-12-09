---
slug: oeis-a129598-karttunen-least-totient-preimage
bibkey: karttunen2007a129598
doi: null
url: https://oeis.org/A129598
triage: theorem
motivation_gids:
  - D5/S3/Factorization/LehmerTotientDichotomy.prime_dvd_totient_of_prime_sq_dvd
  - D5/S3/Factorization/LehmerTotientDichotomy.totient_eq_primeFactors_sub_one_prod
---

# Karttunen's least gcd–totient preimage divisibility

## Problem

> Conjecture 2: for all n > 1, a(n) divides A050399(n).

The quoted comment belongs to Antti Karttunen's A129598 entry. Its formula
identifies `a(n)` with A253560(n) for `n ≥ 2`. The latter is `n` times its
greatest prime factor on that range. The special value A129598(1) is 2.
[A129598 %C and %F](https://oeis.org/A129598/internal) · [A253560 %N and %F](https://oeis.org/A253560/internal)

> Least k such that n = A009195(k) (= gcd(phi(k), k)).

A050399 is the least **positive** preimage, as in its search program starting
at 1. Here `phi` is Euler's totient. The full assertion is that for each
natural `n > 1` there exists a natural `m > 0` with `gcd(m, phi(m)) = n`,
that `m ≤ k` for every positive natural `k` with `gcd(k, phi(k)) = n`,
and that `n * Nat.maxPrimeFac n ∣ m`. [A050399 %N and %o](https://oeis.org/A050399/internal)

## Motivation

The conjecture asks for an extra factor of the greatest prime divisor of
`n` in the first occurrence of gcd-totient value `n`. The leastness clause
gives a way to exclude prime divisors of the preimage that are absent from
`n`. [Preregistration #42099](https://github.com/the-omega-institute/trureturing/issues/42099)

## Gap

The fact that `gcd(m, phi(m)) = n` gives `n ∣ m`. The extra prime factor
requires controlling the prime support of the least preimage, whose
existence is also part of the formal statement. The checked OEIS entries
and bounded project search found the sequence definitions and the separate
Conjecture 1 settlement. The same search found no earlier proof of
Conjecture 2. [Existing OEIS note](../Library/Arith/karttunen2007a129598.md) · [Conjecture 1 dossier](oeis-a129598-gcd-totient-position-refutation.md)

## Route

Write `g(k) = gcd(k, phi(k))`. For positive `a, b` with every prime
of `a` dividing `b`, the totient product formula gives
`phi(ab) = a phi(b)`, so `g(ab) = a g(b)`. For existence take
`r = rad(n)` and `d = g(r)`. Since `d ∣ r ∣ n`, the positive
natural `n/d` divides `n` and its primes divide `r`. Thus
`g((n/d)r) = n`. Choose the least positive preimage `m`.

Suppose a prime `q ∣ m` is absent from `n`. Then `q` does not divide
`phi(m)`. The prime-square totient lemma rules out `q² ∣ m`, so write
`m = qu` with `q` coprime to `u`. Now
`n = gcd(u, (q - 1) phi(u))`. For `d = g(u)`, cancelling `d` and using
coprimality of `u/d` and `phi(u)/d` gives `n = dt` with
`t = gcd(u/d, q - 1)`. Since `t ∣ u` and `0 < t < q`, scaling gives
`g(tu) = td = n` with `tu < m`, contradicting leastness.

Put `p = Nat.maxPrimeFac n` and `r = rad(m)`. The relation `n ∣ m`
gives `p ∣ r`. Every prime `q ∣ r` divides `n` by the preceding
argument, hence `q ≤ p`. The squarefree totient formula gives
`phi(r) = Π(q - 1)` over the primes of `r`. Each `q - 1` is positive
and smaller than `p`, so `p` is coprime to `g(r)`. Their product
`p * g(r)` divides `r`. Since `n = (m/r)g(r)`, scaling by `m/r`
gives `n * p ∣ m`.

## Falsifier

An index `n > 1` with an empty positive preimage set would refute
existence. An index in that range with a certified least positive preimage
`m` for which `n * Nat.maxPrimeFac n` fails to divide `m` would refute
divisibility.

## Evidence

The following type is the statement of the proposed declaration
`D5/S3/Factorization/KarttunenLeastTotientPreimage.result`.

```lean
theorem result (n : ℕ) (hn : 1 < n) :
    ∃ m : ℕ, IsLeast {k : ℕ | 0 < k ∧ k.gcd k.totient = n} m ∧
      n * n.maxPrimeFac ∣ m
```

`Nat.find_spec` and `Nat.find_min'` give the positive preimage witness
and its leastness. The proof uses Mathlib's
`Nat.totient_eq_div_primeFactors_mul` for scaling and the two frozen
Lehmer totient results above for the repeated-prime and squarefree steps.

## Triage

`theorem`. The Scribe resolution is `Proved` for Conjecture 2, with
admission basis `open-problem-resolution` and utility `none`. The statement
ranges over all `n > 1` and uses an unbounded symbolic proof.
Minimality removes every prime divisor of the least preimage `m` that is absent
from `n`, while `n ∣ m` gives the reverse inclusion, so `m` and `n` have exactly
the same prime support.

## ASSUMED-UNVERIFIED

Historical openness beyond the checked OEIS entries and bounded
preregistration search remains unverified.

The D5 proof built. The Reg audit remains incomplete. The attempted registration
reported `declared_unresolved` with a null source binding certificate because
`IE-C050` rejected the external `Nat.gcd` dependency in the reconstructed law.
The attempted mirror was omitted from the delivered diff under CLAUDE.md §3.9.
[Issue #42149](https://github.com/the-omega-institute/trureturing/issues/42149)
