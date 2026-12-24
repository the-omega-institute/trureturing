---
bibkey: telveenus2026permutationpolynomials
authors: A. Telveenus
year: 2026
title: "Permutation Polynomials over ℤₙ and T-quaternion Rings"
doi: 10.48550/arXiv.2608.09136
url: https://arxiv.org/abs/2608.09136v2
claim: "Conjecture 19 proposes p^(2e−2) scaling for the full linear complete permutation polynomial count at prime-power moduli."
strata_touched:
  - D5/S3/Algebra/FiniteRings/TelveenusAffineCountRefutation
  - D5/S3/Algebra/FiniteRings/Telveenus/Counts
license: citation-only
triage: anchor
---

# Telveenus's T-quaternion permutation polynomial count

## Verified locator

<https://doi.org/10.48550/arXiv.2608.09136>

<https://arxiv.org/abs/2608.09136v2>

<https://arxiv.org/pdf/2608.09136v2>

Conjecture 19 and Remark 2 appear on printed page 6 in v2.
[Conjecture 19 and Remark 2](https://arxiv.org/pdf/2608.09136v2#page=6)

## Source scope

Section 2 defines the T-quaternion ring using elements
$w+a(i+j+k)$. Their norm is $w^2+3a^2$. For a linear polynomial
$AX+B$, Theorem 16 explicitly lets $B$ vary over the whole ring.
Proposition 17 gives the twin-unit criterion $A,A+1\in R^\times$
for completeness, with the proof applying the two norm tests.
[Ring definition, p. 3](https://arxiv.org/pdf/2608.09136v2#page=3)
[Theorem 16 and Proposition 17, p. 5](https://arxiv.org/pdf/2608.09136v2#page=5)

Remark 2 lists constants obtained from Programme-2. That code
counts $(w,a)$ passing both tests and has no loop over $B$.
It therefore returns the normalized slope count. Each slope
contributes $p^{2e}$ choices of $B$ to the full count at $p^e$
for $e\ge1$.
[Remark 2](https://arxiv.org/pdf/2608.09136v2#page=6)
[Programme-2, pp. 9–10](https://arxiv.org/pdf/2608.09136v2#page=9)

Hu and Sha count exceptional units $u$ with $u$ and $1-u$ units.
The substitution $u=-A$ identifies their objects with the
admissible slopes.
[Hu and Sha, Corollary 1.4](https://arxiv.org/pdf/1612.04539v4)

## Literature search

The Tier 1 preregistration for #44271 records a bounded check for a
prior resolution of the printed Conjecture 19. The arXiv version
comparison found the same mathematical text in v1 and v2. The
submission history consulted lists v1 and v2. Theorem 16,
Proposition 17, Remark 2, and Programme-2 establish which coefficients
each count includes.
[Issue #44271](https://github.com/the-omega-institute/trureturing/issues/44271)
[Submission history](https://arxiv.org/abs/2608.09136)
[Verified paper](https://arxiv.org/pdf/2608.09136v2)

The recorded searches used the author, title, arXiv identifier, and
the terms “T-quaternion”, “complete permutation”, and “twin units” or
“exceptional units” across the arXiv and bibliographic lookups and the
repository source, issue, and PR searches. The bibliographic lookups
included Crossref title results and the OpenAlex DOI record. The
Semantic Scholar citation lookup was rate-limited. The repository
searches found no earlier duplicate, and the literature lookups located
no publication explicitly correcting the printed full count. Priority
and coverage beyond the searched scope remain unverified.
[Repository identifier search](https://github.com/the-omega-institute/trureturing/issues?q=2608.09136)

Hu and Sha’s general exceptional-unit count gives the slope count via
$u=-A$. Combining it with the independent choices of $B$ from
Theorem 16 gives the full count at positive exponents and hence the
discrepancy with the printed scaling.
[Hu and Sha, Corollary 1.4](https://arxiv.org/pdf/1612.04539v4)
[Telveenus, Theorem 16](https://arxiv.org/pdf/2608.09136v2#page=5)

## Cubic extension in §4

Section 4 asks for the counts of cubic permutation and complete permutation
polynomials over the T-quaternion ring for $n>2$. Telveenus's Theorems
13 and 15 give counts over the scalar ring $\mathbb Z/p^e\mathbb Z$ for
$p>3$ and $e>1$. Proposition 22 treats the T-quaternion ring at $n=2$.
[Telveenus, Theorems 13 and 15, pp. 4–5](https://arxiv.org/pdf/2608.09136v2#page=4) ·
[Proposition 22, pp. 6–7](https://arxiv.org/pdf/2608.09136v2#page=6) ·
[Question, §4, p. 8](https://arxiv.org/pdf/2608.09136v2#page=8)

Dickson's finite-field classification covers normalized permutation
polynomials through degree five, as identified in Fan's §1. The
degree-three consequence used here is that no exact cubic permutes
$\mathbb F_q$ when the characteristic is greater than three and
$q\equiv1\pmod3$. Indeed, the $(q-1)/3$-rd power of an exact cubic
has degree $q-1$. Its sum over the field is the negative of its
nonzero leading coefficient, whereas a permutation would give the
zero sum of the $(q-1)/3$-rd powers of the field elements. For
T-quaternion residue fields above $p>3$, both $q=p$ in the split case
and $q=p^2$ in the inert case satisfy this congruence.
[Dickson, Annals of Mathematics 11, pp. 65–120](https://doi.org/10.2307/1967217) ·
[Fan, §1 and Lemma 12](https://arxiv.org/pdf/1812.02080)

Díaz-Vargas and Sozaya-Chan's Theorem 2.5 gives the lifting criterion
for a finite commutative local ring with nonzero maximal ideal.
A polynomial permutes the ring exactly when its reduction permutes
the residue field and the reduced formal derivative has no zero there.
For completeness, apply both tests to each of $f$ and $f+X$. Field
components use bijectivity directly.
[Díaz-Vargas and Sozaya-Chan, Theorem 2.5, p. 288](https://www.m-hikari.com/ija/ija-2018/ija-5-8-2018/p/diazIJA5-8-2018.pdf#page=4)

Google DeepMind's Formal Papers entry gives both cubic counts at
$n=2$, divisibility by $n^2$ for both counts, and a complete
cubic at $n=3$. The README lists the $n>2$ formula question outside
the formalization's scope. Its quadratic results also address
Proposition 21.
[Formal Papers, § Scope](https://github.com/google-deepmind/formal-papers-2026/tree/main/arxiv/2608.09136#scope) ·
[TQuaternionLowDegPerm.lean](https://github.com/google-deepmind/formal-papers-2026/blob/main/arxiv/2608.09136/Papers/arxiv_2608_09136/TQuaternionLowDegPerm.lean)

The cubic dossier records the bounded search for the two all-moduli
counts, the frozen criterion for the prime split, and a proof of the
modulus-three counterexample to Proposition 21.
[Cubic count dossier](../../Problems/telveenus-2026-cubic-permutation-count.md)
