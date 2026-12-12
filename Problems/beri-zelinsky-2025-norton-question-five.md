---
slug: beri-zelinsky-2025-norton-question-five
bibkey: berizelinsky2025norton
doi: 10.48550/arXiv.2505.08160
url: https://arxiv.org/abs/2505.08160v2
triage: theorem
motivation_gids:
  - D5/S3/Arith/Abundancy/BeriZelinskyQuestion6.result
---

# Beri and Zelinsky’s Question 5 on strict Norton and KS separation

## Problem

> Question 5. Is $a(n)>KS(n)$ for all $n$?

The question appears in §2 of Satvik Beri and Joshua Zelinsky’s *On near
superperfect numbers, the Goormaghtigh conjecture, and Mertens’ theorem*.
Let $P_r$ be the $r$-th prime for $r\ge1$, with $P_1=2$. Equation (11)
defines $a(n)$ as the least positive length for which the Norton product
strictly exceeds two. Both arXiv PDFs give the quoted Question 5
verbatim and reproduce the same issue in equation (12). On p. 8, both
versions use the fixed upper endpoint $n+a(n)-1$ and place $1/P_r^2$
outside the product, leaving that occurrence of $r$ unbound. The arXiv v2 HTML has the same
rendering. The preceding proof of Theorem 3 uses the perturbation in
each per-prime factor.
[arXiv PDF v1](https://arxiv.org/pdf/2505.08160v1) · [arXiv PDF v2](https://arxiv.org/pdf/2505.08160v2) · [Question 5](https://arxiv.org/html/2505.08160v2#Thmtheorem5) · [Equation (12)](https://arxiv.org/html/2505.08160v2#S2.E12)

The arXiv submission history lists two versions, v1 on 13 May 2025 at
01:38:10 UTC and v2 on 22 May 2025 at 13:54:44 UTC.
[Submission history](https://arxiv.org/abs/2505.08160)

With the variable endpoint $n+k-1$ and the additive term inside each
factor, the thresholds for every $n\ge1$ are

$$
a(n)=\min\left\{k\ge1:2<\prod_{r=n}^{n+k-1}\frac{P_r}{P_r-1}\right\},
\qquad
KS(n)=\min\left\{k\ge1:2<\prod_{r=n}^{n+k-1}
  \left(\frac{P_r}{P_r-1}+\frac{1}{P_r^2}\right)\right\}.
$$

Both versions give `KS(3) = 5` on page 8. With the factors above,
the product from the third prime through the first five factors is
$73039188560769/37066020992000 < 2$. The sixth factor raises it to
$4293081194294089/2058589781248000 > 2$. Hence $KS(3)=6$ under this
interpretation.
[arXiv PDF v1](https://arxiv.org/pdf/2505.08160v1#page=8) · [arXiv PDF v2](https://arxiv.org/pdf/2505.08160v2#page=8)

The theorem `BeriZelinskyQuestion5.ks_lt_a` states
`∀ n : ℕ, KS n < a n`. The formal start is `prime (n - 1)` in zero-based
prime indexing. It matches $P_n$ for every $n\ge1$, and natural
subtraction makes $n=0$ repeat the $n=1$ block.
[Lean source](../D5/S3/Arith/Abundancy/BeriZelinskyQuestion5.lean)

## Motivation

The perturbation increases every prime factor, so $KS(n)\le a(n)$.
The frozen Question 6 convergence result, `BeriZelinskyQuestion6.result`,
gives eventual strict separation. Question 5 asks for strict separation
at every positive starting index, including the small starts.

## Gap

Strict separation requires the accumulated perturbation to cover any
overshoot of two when the perturbed product first crosses. Question 6’s
crossing specifications establish that both minima are attained. The
new argument bounds the overshoot for large starts and checks all
remaining starts with finite interval certificates.

## Route

For $P=P_n\ge64$, take $k=KS(n)$ and $B=P_{n+k-1}$. There are exactly $k$
primes in $[P,B+1)$. At most two per block of six are coprime to six,
giving $k\le2(\lfloor(B+1-P)/6\rfloor+1)$ and hence
$3k\le B+7-P\le B$.

Write $f(q)=q/(q-1)+1/q^2$ and $d(q)=\log(1+(q-1)/q^3)$ for those
primes. Since $\log f(q)<32/(31q)$, the strict crossing and the weak
bound $2/3\le\log 2$ give $\sum_q 1/q>31/48$. Cauchy–Schwarz and
$d(q)>31/(32q^2)$ give

$$
\sum_q d(q)>
  \frac{3(31/32)(31/48)^2}{B}
  =\frac{29791}{24576B}>\frac{9}{8B}>\frac{32}{31B}>
  \log f(B).
$$

The excess of the perturbed log product above $\log 2$ is at most its
last increment $\log f(B)$ by first-crossing minimality. Subtracting the
perturbation leaves the Norton product strictly below two at length $k$.
The Norton products increase with length, so $k<a(n)$.

For $P<64$, the 18 rows cover every prime start from 2 through 61.
Each row uses a closed interval $[P,X]$ with a verified prime endpoint
$X\le6000$ and enumerates each prime in the interval exactly once.
The largest listed endpoint is 4231. The checker rounds the Norton
product up and the KS product down at scale $2^{64}$ and transfers the
bounds to the real products on the same interval. Every KS lower bound
exceeds two. The Norton upper bound is below two except for $(P,X)=(2,2)$,
where it equals two. Because crossing requires strictly exceeding two,
the interval length $k$ certifies $KS(n)\le k<a(n)$. A witness interval
can extend beyond the first KS crossing.

## Falsifier

A positive index with equal first-crossing lengths would refute the
claim. At $n=1$ the first Norton product is exactly two and the first
KS product is $9/4$. Using a weak crossing threshold would give both
lengths as one in this case.

## Evidence

Preregistration #43630 records the positive-index claim and the strict
threshold. The elementary proof update records the modulo-six and
Cauchy–Schwarz argument and the finite certificate branch.
[#43630](https://github.com/the-omega-institute/trureturing/issues/43630) · [Elementary proof update](https://github.com/the-omega-institute/trureturing/issues/43630#issuecomment-7647499488)

The canonical scoped `make lean` compile passed for Q5, Q6, and the
three existing Reg consumers.

The full axiom closure of `ks_lt_a` is `Classical.choice`,
`Quot.sound`, and `propext`.

The scoped Lean report validated the Q5 Reg source-equivalence audit
`D5.S3.Arith.Abundancy.BeriZelinskyQuestion5.ks_lt_a.audit` with status
`declared_validated`.
[Q5 Reg mirror](../Reg/D5/S3/Arith/Abundancy/BeriZelinskyQuestion5.lean)

The bounded priority screen reported no earlier settlement of the exact
all-index inequality in the sources it covered. Its reported scope
included the arXiv v2 paper, Zelinsky’s 2021 and 2023 Norton-threshold
papers, and the repository’s Question 6 result. The priority assessment
is conditional on the screen’s reported coverage and accuracy.

## Triage

- **Proved in the canonical Lean build.** The corrected interpretation of
  Question 5 holds for every positive prime index. The theorem has
  only the argument `n : ℕ`. The uniform perturbation estimate and
  certified finite branch supply the all-index comparison
  (`proof_shape: content`).
- **Sharpness.** At $n=1$ the first two Norton products are $2$ and $3$,
  and the first KS product is $9/4$. Thus $a(1)=2$ and $KS(1)=1$,
  attaining the minimum uniform length gap of one.
- **Consequence of the proof bounds.** The Norton product at length
  $KS(n)$ equals two for formal indices $n=0,1$. For $n\ge2$ it is
  strictly below two. In the finite branch for $P\ge3$, the Norton
  product at the certificate length is already strictly below two, and
  $KS(n)$ is at most that length. The large-start argument gives the
  same strict product bound directly. The public theorem states the
  length comparison.

## ASSUMED-UNVERIFIED

The eight lemmas made public in Question 6 to support this proof await
four-slot registration in their owning module.
[Audit issue #43666](https://github.com/the-omega-institute/trureturing/issues/43666)

The author TeX, independent verification of the bounded priority screen,
and worldwide priority remain unverified. Any priority claim or admission
on the basis of an external open-problem resolution is conditional on
that literature verification.
