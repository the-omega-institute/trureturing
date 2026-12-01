---
slug: greenfield-greenfield-conjecture-one-refutation
bibkey: greenfield1998bertrand
doi: null
url: https://cs.uwaterloo.ca/journals/JIS/green.html
triage: theorem
motivation_gids:
  - D5/S0/Certificates/Polynomials/GreenfieldCBRefutation.result
---

# Greenfield–Greenfield Conjecture 1

## Problem

For every integer-coefficient polynomial positive at each positive integer,
the conjecture asserts eventual combinatorial Bertrand pairing if and only
if the bivariate sum f(x)+f(y) is irreducible and its coefficient gcd is 1.
Definition 2 requires one threshold K such that for each k > K the entire
prefix f(1), …, f(2k) splits into k disjoint pairs with prime sums.
[Published article](https://cs.uwaterloo.ca/journals/JIS/green.html)

## Motivation

Irreducibility and coefficient gcd constrain the polynomial globally.
A pairing imposes an additional constraint on how often values in one
residue class can occur within each prefix.

## Gap

No earlier resolution was located in the bounded literature review. The nearby
citation by Chen, Fu, and Guo concerns Hamiltonicity in ordinary prime-sum
graphs. The review covered its abstract and references. Its full text remains
unverified. The linked OEIS sequences concern integers or unshifted
squares. [zbMATH record](https://zbmath.org/1196083) ·
[Chen–Fu–Guo](https://doi.org/10.1007/s00373-020-02241-1)

## Route

Encode each pairing by an involution without fixed points on the indices
of the prefix. Take f(n)=n²+2. The coefficient of x² in f(x)+f(y) is 1.
A factorization of the monic quadratic in x would give two linear factors
whose constant terms at y=0 sum to zero and multiply to 4. Their product
would therefore be the negative of a square.

## Falsifier

Every index n not divisible by 3 gives a value divisible by 3. Two such
values sum to a multiple of 3 greater than 3. Thus each such index needs
a distinct partner divisible by 3. In a prefix of length 2k with k≥1,
only ⌊2k/3⌋ indices are divisible by 3, while more than k require one.

## Evidence

- Settling declaration is D5/S0/Certificates/Polynomials/GreenfieldCBRefutation.result.
- The proposition retains both directions and the universal quantifier over
  integer-coefficient polynomials taking positive values at every positive integer.
- The proof establishes that every positive even prefix fails for the
  witness. Taking k=K+1 rules out any threshold.

## Triage

### What the settlement shows

Proved by the settling declaration. The formal result refutes sufficiency using irreducibility in ℤ[x,y].
The same witness works over ℚ[x,y] and ℝ[x,y] by the ordered-ring
irreducibility argument. The settling declaration uses the integer case.
Open. A candidate sufficient condition must exclude the demonstrated modular
pairing obstruction. Sufficiency under stronger local hypotheses and the
converse remain outside this result. The paper’s other questions are
independent of this witness.

## ASSUMED-UNVERIFIED

Publication priority remains undetermined. The source leaves the coefficient
ring for irreducibility implicit. The formal claim specifies ℤ[x,y].
