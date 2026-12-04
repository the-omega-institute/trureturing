---
slug: hopkins-munagi-2025-affine-scaled-arndt-compositions
bibkey: hopkinsmunagi2025scaledarndt
doi: 10.48550/arXiv.2509.20521
url: https://arxiv.org/pdf/2509.20521v1#page=4
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Compositions/AffineScaledArndt
---

# Hopkins–Munagi affine scaled Arndt compositions

## Problem

Brian Hopkins and Augustine Munagi ask for a unified treatment in *Scaled
Arndt Compositions*, arXiv:2509.20521v1, §3, p. 4, sole paragraph.

> A natural next step in the study, following [4, 5] for Arndt’s original
> compositions, is to consider compositions satisfying
> $sc_{2i-1}>tc_{2i}+k$ for each positive $i$ where $s$ and $t$ are
> relatively prime positive integers and $k$ is any integer. We have
> established a few partial results, but encourage research into a unified
> treatment of this problem.

Let $A_{s,t,k}(n)$ count ordered lists of positive integer parts summing to
$n$. Starting from the left, require $sa>tb+k$ on every complete consecutive
pair $(a,b)$. A final singleton can be any positive part. The empty list is
the unique composition at $n=0$. The coefficient formula holds for every
integer $n\ge 0$, every $k\in\mathbb{Z}$ and every pair of positive integers
$s,t$. The recurrence holds for $n>0$ with initial value $A_{s,t,k}(0)=1$.
The scales may share a common factor. The treatment uses the strict inequality
in §3 and follows §2 for both pairing and the empty composition.
[Pairing in §2](https://arxiv.org/pdf/2509.20521v1#page=1) ·
[Empty composition in §2 and affine question in §3](https://arxiv.org/pdf/2509.20521v1#page=4)

## Motivation

One recurrence and one rational generating function handle all signed offsets
and positive scales. An offset held fixed changes how common factors of the
scales affect the constraint. Indeed, when $s=gs'$ and $t=gt'$ for a positive
integer $g$, the integer comparison is equivalent to
$s'a>t'b+\lfloor k/g\rfloor$. The formulas apply directly with either
parameter choice.

## Gap

The paper's §2, Theorem 1 and Corollary 2, treat $k=0$.
Hopkins and Tangboonduangjit's *Arndt and De Morgan Compositions*, §4,
treats signed shifts for $s=t=1$. The checked literature contains these
specializations, and the unified enumeration is the target registered in
issue #39658. [Scaled case](https://arxiv.org/pdf/2509.20521v1) ·
[Unscaled signed shifts](https://math.colgate.edu/~integers/aa64/aa64.pdf) ·
[Preregistration](https://github.com/the-omega-institute/trureturing/issues/39658)

## Route

At pair weight $w$, substitute $a=w-b$. Strictness gives
$(s+t)b\le sw-k-1$. Intersecting with $1\le b\le w-1$ gives
$p(w)=\max(0,\min(w-1,\lfloor(sw-k-1)/(s+t)\rfloor))$ for $w\ge 2$.
The first pair leaves an independent suffix of weight $n-w$.
For $n>0$, the singleton $(n)$ contributes one and
$A_{s,t,k}(n)=1+\sum_{w=2}^{n}p(w)A_{s,t,k}(n-w)$.

For a positive second part $b$, set
$m(b)=\max(1,\lfloor(tb+k)/s\rfloor+1)$.
Replace a valid pair $(a,b)$ by $a-m(b)$ ones followed by $b+m(b)$.
The marker $b+m(b)>1$ increases strictly with $b$, so each marker and
its preceding ones recover the corresponding pair. A terminal singleton
$c$ becomes $c$ terminal ones. An empty list maps to itself.

Write $L=s+t$, $B=\max(0,\lfloor(s-k-1)/t\rfloor)$, and for $1\le r\le s$
let $b_r=B+r$ and $d(r)=b_r+\lfloor(tb_r+k)/s\rfloor+1$.
The allowed part sizes are $1,\ldots,B+1$ and the disjoint progressions
$d(r)+qL$ for integers $q\ge 0$. Summing their series and taking sequences
of such parts gives, for every $n\ge 0$,

$$
A_{s,t,k}(n)=[x^n]\frac{1-x^L}
{(1-x^L)\bigl(1-\sum_{j=1}^{B+1}x^j\bigr)-\sum_{r=1}^s x^{d(r)}}.
$$

The floors in the exponent and bound formulas round toward negative infinity.
The quotient is in $\mathbb{Z}[[x]]$. Its denominator has constant
coefficient $1$.

## Falsifier

A direct positive-list count at any admissible tuple $(s,t,k,n)$ that
differs from the recurrence or the coefficient would falsify the
corresponding formula. At $(2,3,-4,4)$ the first pair $(1,2)$ has
equal sides and is excluded. Directly, the valid lists are
$(4)$, $(3,1)$, $(2,2)$, $(2,1,1)$, $(1,1,2)$ and $(1,1,1,1)$.
The recurrence gives $1+2+1+2=6$.

## Evidence

In `D5/S3/Combinatorics/Compositions/AffineScaledArndt.lean`,
`Paired` checks the complete pairs and returns true on a singleton
and on the empty list. `count` takes the finite cardinality of the
corresponding subtype of Mathlib's `Composition n`.
`count_recurrence` requires positive $s,t,n$.
`count_eq_coefficient` requires positive $s,t$ and allows every
natural $n$ and integer $k$. It is the theorem carrying
`OpenProblemResolutionClaim` with outcome `Proved`.
`count_zero` states the value at $n=0$ for all natural $s,t$ and signed $k$.

## Triage

- **Proved in Lean.** The finite recurrence for every positive weight and the
  exact formal power series coefficient for every natural weight give the
  uniform enumeration asked for in §3. See `count_recurrence` and
  `count_eq_coefficient`.
- **Proved in Lean.** The `Paired` definition and the first-pair decomposition
  account for the unrestricted last singleton. The unique empty composition
  is counted by `count_zero`.
- **Proved by direct enumeration.** The tuple in the Falsifier section
  gives six compositions and illustrates the strict equality boundary.
- **Literature scope.** The source requests a unified treatment in broad
  terms. The resolution here is uniform exact enumeration, with a
  recurrence and a closed rational coefficient formula. [§3](https://arxiv.org/pdf/2509.20521v1#page=4)

## ASSUMED-UNVERIFIED

The authors mention partial results in §3 without specifying them there.
Their precise scope and unpublished priority are unverified.
