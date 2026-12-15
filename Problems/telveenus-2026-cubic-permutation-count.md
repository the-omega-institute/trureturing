---
slug: telveenus-2026-cubic-permutation-count
bibkey: telveenus2026permutationpolynomials
doi: 10.48550/arXiv.2608.09136
url: https://arxiv.org/abs/2608.09136v2
triage: theorem
motivation_gids:
  - D5/S3/Algebra/FiniteRings/TelveenusAffineCountRefutation.result
---

# Telveenus's cubic permutation polynomial question

## Problem

> Open Question: Find a formula or a relation between cubic permutation and
> complete permutation polynomials over T-quaternion ring SZn for n > 2.

The question appears in §4, printed p. 8 of A. Telveenus's
*Permutation Polynomials over ℤₙ and T-quaternion Rings*. For each
integer $n>2$, count formal polynomials $f=AX^3+BX^2+CX+D$ with $A\ne0$.
The permutation count requires bijective evaluation of $f$. The
complete count requires bijective evaluation of both $f$ and $f+X$.
Each admissible quadruple contributes once, including every choice
of $D$.
[Paper, §4, p. 8](https://arxiv.org/pdf/2608.09136v2#page=8) · [Issue #44463](https://github.com/the-omega-institute/trureturing/issues/44463)

## Motivation

The affine count in the same ring distinguishes the allowed slopes
from the freely varying output constant. A cubic likewise admits every
constant once its three nonconstant coefficients qualify, since adding
a constant translates the outputs of both $f$ and $f+X$. Proposition 22
uses this counting convention at modulus $2$. The question asks for
the full counts for $n>2$.
[Theorem 16, p. 5](https://arxiv.org/pdf/2608.09136v2#page=5) · [Proposition 22 and its proof, pp. 6–7](https://arxiv.org/pdf/2608.09136v2#page=6)

## Gap

For a composite modulus a cubic coefficient can vanish in some CRT
components. Exact degree three excludes only the case where that
coefficient vanishes in every component. The counts therefore require
two local tallies for each predicate, one allowing all cubic
coefficients and one fixing the cubic coefficient to zero. The
ramified reductions at $2$ and $3$ supply separate local cases.

Proposition 21 asserts that quadratic permutation polynomials do not
exist for $n>2$. At $n=3$, the ring is $\mathbb F_3[t]/(t^2)$, where
$t\ne0$, so $X+tX^2$ has exact degree two. For $x=w+at$ we have
$tx^2=tw^2$. Thus evaluation sends $(w,a)$ to $(w,a+w^2)$, and
$X-tX^2$ evaluates to its inverse $(w,a)\mapsto(w,a-w^2)$.
The zero-leading-coefficient subtraction therefore has to include
qualifying quadratics as well as qualifying polynomials of lower degree.
[Telveenus, Proposition 21, p. 6](https://arxiv.org/pdf/2608.09136v2#page=6)

## Route

Write $t=i+j+k$. The quaternion cross terms cancel in pairs and
$t^2=-3$. The quaternion basis gives unique coordinates $w+at$.
Thus $R_n=(\mathbb Z/n\mathbb Z)[t]/(t^2+3)$ models the paper's ring.
In Lean this is the quadratic algebra over $\operatorname{ZMod}(n)$
with parameters $-3$ and $0$.
[Paper, §2, p. 3](https://arxiv.org/pdf/2608.09136v2#page=3)

Apply the Chinese remainder theorem to both coordinates. For each
distinct prime $p\mid n$, the residue fields above $p$ have sizes as
follows.

| Prime | Sizes contributed to the multiset $(q_i)_i$ |
| --- | --- |
| $p=2$ or $p=3$ | $p$ |
| $p>3$ and $p\equiv1\pmod3$ | $p,p$ |
| $p>3$ and $p\equiv2\pmod3$ | $p^2$ |

For a prime $p>3$, the frozen Eisenstein criterion
$\operatorname{IsSquare}(-3\text{ in }\mathbb F_p)\iff p\equiv1\pmod3$
is `D5.S3.PrimeForms.Splitting.EisensteinCriterion.neg_three_isSquare_iff`.
In that case $t^2+3$ has two distinct roots over $\mathbb F_p$, so its
quotient has two residue fields of size $p$. In the other case the
quadratic is irreducible, giving one field of size $p^2$.
[Eisenstein criterion](../D5/S3/PrimeForms/Splitting/EisensteinCriterion.lean#L30) ·
[Freeze record](../Golden/Frozen/state/D5/S3/PrimeForms/Splitting/EisensteinCriterion.lean.json)

Let $J$ be the kernel of reduction to the product of residue fields.
Set $K=|J|=n^2/\prod_i q_i$ and set $\eta=2$ if $3\mid n$, with
$\eta=1$ otherwise.

For each prime-power component the coefficient counts use the residue
polynomials and their lifts. The two residue weights are $q(q-1)$ and
$q(q-2)$ per field of size $q$. The ordinary permutation tally with
unrestricted cubic coefficient has an extra factor of two at $3$.
The complete tally has no such factor. CRT gives the products of the
unrestricted tallies and the products of the zero-cubic-coefficient
tallies. Subtract the latter products from the former to obtain the
two exact-degree counts.

$$
\begin{aligned}
N_{\mathrm{perm}}(n) &= K^3(\eta K-1)\prod_i q_i(q_i-1),\\
N_{\mathrm{complete}}(n) &= K^3(K-1)\prod_i q_i(q_i-2).
\end{aligned}
$$

## Falsifier

A modulus $n>2$ at which either formula disagrees with direct enumeration
over $A\ne0$ and all $B,C,D$ falsifies the corresponding count. The
enumeration tests the size of the image of $f$, and also of $f+X$ for
completeness, against $n^2$.

## Evidence

The Lean module `D5/S3/Algebra/FiniteRings/Telveenus/Counts` contains both count theorems.
The two declaration handles are
`D5/S3/Algebra/FiniteRings/Telveenus/Counts.cubic_permutation_card`
and `D5/S3/Algebra/FiniteRings/Telveenus/Counts.cubic_complete_card`.
Both statements apply to every modulus $n>2$ and count the subtypes of
$\operatorname{Polynomial}(R_n)$ of natural degree three with the
respective bijectivity predicates.

Direct enumeration in the coordinate ring at $n=3,4,6$ gives the
following pairs, in agreement with the formulas. It suffices to
enumerate $D=0$ and multiply by $n^2$, since output translation
preserves both bijectivity tests.

| $n$ | Permutation | Complete |
| ---: | ---: | ---: |
| 3 | 810 | 162 |
| 4 | 7,168 | 0 |
| 6 | 28,512 | 0 |

### Literature search

The arXiv submission history listed v1 and v2. The OpenAlex search
for “cubic complete permutation polynomials T-quaternion” returned
1,311 hits and displayed the first 10. Its citation query for
`W7202222685` returned zero indexed citing works. The Crossref
bibliographic query “cubic permutation polynomials finite rings
classification modulo” returned 10 records. The GitHub issue and PR
search for “Telveenus” in this repository returned three records,
covering affine and unit counts.
[arXiv submission history](https://arxiv.org/abs/2608.09136) ·
[OpenAlex text search](https://api.openalex.org/works?search=cubic%20complete%20permutation%20polynomials%20T-quaternion&per-page=10) ·
[OpenAlex citation query](https://api.openalex.org/works?filter=cites:W7202222685) ·
[Crossref query](https://api.crossref.org/works?query.bibliographic=cubic%20permutation%20polynomials%20finite%20rings%20classification%20modulo&rows=10) ·
[Repository search](https://github.com/the-omega-institute/trureturing/issues?q=Telveenus)

The records examined did not supply both exact-degree counts for all
$n>2$. The related sources cover finite-field classification,
finite-local-ring lifting, or parts of the T-quaternion problem.
[Related sources and their scope](../Library/Algebra/telveenus2026permutationpolynomials.md#cubic-extension-in-4) ·
[Issue #44463](https://github.com/the-omega-institute/trureturing/issues/44463)

## Triage

Theorem. Tier 1 under §3.6 because this is a question posed in the
final part of §4 of a 2026 paper.
[Tier criteria](../CLAUDE.md#36-开放问题三档与研究线) ·
[Telveenus, §4, p. 8](https://arxiv.org/pdf/2608.09136v2#page=8)

The formulas cover the full modulus range $n>2$. Every even
modulus has zero complete count because its residue fields include a
field of size two. When $K=1$, both counts vanish since $3$ cannot divide
$n$ in this case and hence $\eta=1$.

## ASSUMED-UNVERIFIED

Literature coverage beyond these checks and priority for the formulas
remain unverified.
