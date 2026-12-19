---
bibkey: defranco2026on
authors: Mario DeFranco
year: 2026
title: On periodic sequences arising from multiplying by powers of 3
doi: null
url: https://arxiv.org/abs/2612.20192v1
claim: "Section 5.2 asks whether every successive sieve interval contains a twin-prime analogue and which admissible inputs make the prime indicator equal to one."
strata_touched:
  - D5/S3/Arith/Primes/DeFrancoTwinPrimeAnalogue
license: citation-only
triage: anchor
---

# DeFranco’s twin-prime analogue question

## Verified locator

- Canonical abstract URL https://arxiv.org/abs/2612.20192v1
- Versioned full text [§5.2, “Twin primes”](https://arxiv.org/html/2612.20192v1#S5.SS2)
- Printed page 18 [versioned PDF](https://arxiv.org/pdf/2612.20192v1#page=18)

## Source statement

The section asks “whether the sequence \(M_i\) grows sufficiently fast such
that there is at least one ‘twin-prime analogue’ in each interval
\([M_i,M_{i+1}]\).” It ends the indicator paragraph by asking which values
of \(i\) and \(k_j\) result in a 1. The paper gives \(M_0=1\), starts the
sieve at 1, and requires a list of at least two integers greater than 1.
It uses a set of seeds for the sieve and a product indexed by the list
for the initial modulus, so the product retains repeated seeds.

A twin analogue has positive integer witnesses \(r,t_1,t_2\) with
\(n_1=rM_1-t_1\) and \(n_2=rM_1+t_2\). The source requires
\(n_1\in A_i\cup A_{i+1}\), \(n_2\in A_{i+1}\),
\(t_2-t_1<M_1\), and exclusion of \(t_2\) and \(M_1-t_1\) from the
positive multiples of the seeds. Both numbers must be prime for a
twin-prime analogue. The source checks closed interval membership on
\(n_2\) and describes the indicator using the next survivor set
intersected with the interval. The proved statement places both primes
in that intersection, in its strict interior.

The displayed conditions permit the pair \((7,17)\) for seeds \((2,3)\)
at stage 1. Both are in \(B_2\) and the witness is \((2,5,5)\).
This gives a gap of 10 and contradicts the adjacent special-case
sentence about ordinary twin primes under the displayed definition.
The section also gives an individual-prime test and a Boolean for pairs
without the primality requirement. The same witnesses also make the
nonprime pair Boolean true by dropping primality. The final sentence proposes a different sieve that
retains only 1 and primes. The proof concerns the original recurrence.

## Literature scope

The exact-title, arXiv identifier and twin-prime analogue searches in the
preregistration found no prior resolution. The proof uses Bertrand’s
postulate from the pinned Mathlib. The search supports a tier-one
preregistration and leaves global completeness and priority unverified.
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/44797)
