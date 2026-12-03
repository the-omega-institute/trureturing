---
slug: shen-zhong-2026-horn-orbit-entry-levels
bibkey: shenzhong2026parriloseparators
doi: 10.48550/arXiv.2608.27743
url: https://arxiv.org/abs/2608.27743v1
triage: theorem
motivation_gids:
  - D5/S3/QuadraticForms/HornOrbitLevels.result
  - D5/S3/QuadraticForms/HornOrbitLevels.adjacent_strict
---

# Every positive Parrilo entry level on the unshifted Horn orbit

## Problem

Shen and Zhong ask in Section 15's first question whether the entry-level map
$\iota(D)=\min\{r:DHD\in K_5^{(r)}\}$ on the unshifted positive diagonal orbit
of the Horn matrix attains every positive integer. Remark 8.2 gives the same
question after the result on recurrence at arbitrarily large levels.
[Section 15, p. 31](https://arxiv.org/pdf/2608.27743v1#page=31) ·
[Remark 8.2, p. 18](https://arxiv.org/pdf/2608.27743v1#page=18)

For a real symmetric matrix $M$, write $s(x)=\sum_i x_i^2$ and
$p_M(x)=\sum_{i,j}M_{ij}x_i^2x_j^2$. Membership in $K_n^{(r)}$ means that
$s(x)^rp_M(x)$ is a finite sum of squares of real polynomials. The Horn
matrix $H$ has diagonal and nonedge entries $1$ and cycle-edge entries
$-1$. The permutation $(1,3,5,2,4)$ from these coordinates to the paper's
convention fixes the first coordinate.

## Motivation

The result witnesses each level on the single ray
$D(t)=\operatorname{diag}(1/t,1,1,1,1)$ with $t\in\mathbb Q$ and $t\ge1$.
It supplies a separator at each adjacent step within a fixed dimension.
[Preregistration #36580](https://github.com/the-omega-institute/trureturing/issues/36580)

## Gap

Unbounded recurrence allows missing levels. Finite-level membership of
every positive scaling gives no strict increase between successive
attained thresholds. The required step is to enlarge the feasible
parameter interval strictly when one multiplier is added.

## Route

The diagonal substitution converts membership to a certificate for
$L_t^r p_H$, where $L_t=s+(t-1)x_0^2$. Laurent and Vargas's level-one
characterization and Schweighofer and Vargas's weighted Horn identity give
SOS certificates for $sp_H$ and $(s+x_0^2)p_H$. A difference-of-powers
identity combines these with the certificate at $t$ to admit some $u>t$
at the next level.
[Laurent–Vargas, Theorem 3.8](https://arxiv.org/pdf/2109.12876v1#page=9) ·
[Schweighofer–Vargas, Lemma 33](https://arxiv.org/pdf/2310.12853v1#page=16)

Each positive level has a closed initial feasible interval. An unbounded
interval would concentrate the normalized multiplier on $x_0$. The
closed homogeneous SOS cone and square-factor cancellation would then
make the Horn quartic SOS, contradicting the constraints at its zeros
on the odd cycle. Strict enlargement and rational density produce the
witnesses between attained endpoints. The classical first step uses $t=1$.
[Reznick, p. 4](https://arxiv.org/pdf/math/0306163v1#page=4) ·
[Dickinson–Dür–Gijben–Hildebrand](https://doi.org/10.1007/s11590-012-0523-3)

## Falsifier

A positive integer omitted by the entry-level map would refute the source
assertion. The formal witness lies in $K_5^{(r)}$ and is excluded from
$K_5^{(r-1)}$. Multiplication by $s$ gives nesting and excludes every
earlier level.

## Evidence

The frozen declaration `D5/S3/QuadraticForms/HornOrbitLevels.result` gives
$\forall r\in\mathbb N,\ r\ge1\Rightarrow\exists t\in\mathbb Q,\ t\ge1$
with $D(t)HD(t)\in K_5^{(r)}\setminus K_5^{(r-1)}$. Both declarations in
the Blueprint use the three standard Lean axioms `Classical.choice`,
`Quot.sound` and `propext`.
[Blueprint](../Blueprint/D5/S3/QuadraticForms/HornOrbitLevels.md)

## Triage

### What the settlement shows

Gulati, Nechita and Park ask in arXiv v4 Question 8.21 whether
$K_n^{(r)}\subseteq K_n^{(r+1)}$ is strict for every $n\ge5$ and $r\ge1$.
The companion `D5/S3/QuadraticForms/HornOrbitLevels.adjacent_strict` proves
this for every $n\ge5$ and $r\ge0$, including the classical first step.
The even-form SOS representation substitutes the sum of squares in each
fiber for one original squared variable. Restricting to one representative
per fiber transfers exclusion at the lower level.
Shen and Zhong's November Online Resource 2 documents a dimension-six
duplication of one shifted separator. The Lean lift applies at every level
and in every dimension at least five.
[Online Resource 2](https://doi.org/10.5281/zenodo.24379039)
[GNP v4, Question 8.21, p. 48](https://arxiv.org/pdf/2509.15201v4#page=48)

The thresholds give existence. Section 15's third question on uniform
explicit certificates remains outside the scope of these declarations.

## ASSUMED-UNVERIFIED

Current-edition openness and first priority remain unverified. The final
GNP journal body and the revised Shen–Zhong article and Online Resource 1
remain unread. Reg remains unfinished for both declarations. The linked
record identifies the missing compiled source selectors, reconstruction
and template evidence.
[Reg gap](https://github.com/the-omega-institute/trureturing/issues/36580#issuecomment-7309758447)
