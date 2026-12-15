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
polynomials over the same ring for $n>2$. The dossier gives both formulas
for formal polynomials of exact degree three, including every admissible
constant.
[Paper, §4, p. 8](https://arxiv.org/pdf/2608.09136v2#page=8)
[Cubic count dossier](../../Problems/telveenus-2026-cubic-permutation-count.md)
