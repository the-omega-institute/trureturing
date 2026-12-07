---
slug: perkovic-placke-2026-remark-2-11
bibkey: perkovicplacke2026linearconstraints
doi: null
url: https://arxiv.org/pdf/2612.00406v1
triage: theorem
motivation_gids:
  - D5/S1/Dynamics/Symbolic/FractalExcitation/SeparatedSyndrome
  - D5/S1/Dynamics/Symbolic/FractalExcitation/WeightBounds
  - D5/S1/Dynamics/Symbolic/FractalExcitation/LogWeight
---

# Exponential flipped-bit growth in fractal excitations

## Problem

Perković and Placke, *On the Structure of Translation-Invariant, Linear Constraint
Models in Two Dimensions*, arXiv:2612.00406v1, Remark 2.11, p. 12, write

> Numerically, we observe that there always exists a choice of excitation for
> which the number of flipped bits in $E_r$ grows exponentially with $r$.

Use the infinite lattice and the finite configurations of Definition 2.4.
Let $R=\mathbb F_2[x^{\pm1},y^{\pm1}]$ and let $H:R^q\to R^m$ be
$R$-linear, for arbitrary finite ranks $q,m$. A configuration is a finite
Laurent polynomial in each labelled bit or check type. Its weight counts
the pairs of type and lattice site with nonzero coefficient.

For each $f\ne0$ and every witness $p\in R^q,e\in R^m$ with
$Hp=fe$ and $e\notin\operatorname{im}H$, write $t=|\operatorname{supp}f|$,
$D=\operatorname{diam}_\infty(\operatorname{supp}_{\rm sp}e)$,
and $a$ for the maximum of one and the max-norm displacement of any
nonzero term in the origin columns of $H$. Appendix C constructs
$E_r=f^{2^r-1}p$. For every natural $r$, this family satisfies

$$
HE_r=f^{2^r}e,\qquad \operatorname{wt}(E_r)\le\operatorname{wt}(p)t^r.
$$

For every $r$ with $D<2^r$ and every finite $Q$ with $HQ=f^{2^r}e$,

$$
2^r\le D+2a\operatorname{wt}(Q).
$$

For $2^r\ge\max(1,2D)$ this yields
$2^r\le4a\operatorname{wt}(Q)$. In particular the constructed family
has $\log\operatorname{wt}(E_r)=\Theta(r)$ for each fixed witness.
Definition 2.4 supplies such witnesses for every fractal generator.
The exact existential theorem is
`D5/S1/Dynamics/Symbolic/FractalExcitation/LogWeight.remark_2_11_log_weight`.

## Motivation

Proposition 2.10 and Appendix C bound the syndrome energy and establish
exponential spatial diameter. A diameter estimate alone leaves the number
of flipped bits unquantified. The lower bound on the entire finite
preimage fiber establishes the additional cardinality constraint even
when the excitation map has a nontrivial kernel.

## Gap

The prospective registration [#40588](https://github.com/the-omega-institute/trureturing/issues/40588)
records the pinned source, exact strengthened target, literature search
and acceptance criteria. Haah, arXiv:1204.1063v4 §5, and his thesis
arXiv:1305.6973v1 §3.5 provide the cokernel and Frobenius framework.
Bravyi and Haah, arXiv:1105.4159v1 Theorem 3, and Haah's thesis §6.2
use support paths under stabilizer topological-order and no-strings
hypotheses. The registration's literature screen found no exact
settlement of Remark 2.11 in the searched sources.

## Route

1. A nonzero one-term Laurent polynomial is an invertible monomial.
   Translating back a preimage would contradict the cokernel obstruction.
   Thus the multiplier has at least two terms.
2. The characteristic-two power rule dilates the exponents of $f$ by
   $2^r$. Each translated pattern $e$ keeps its individual shape.
   Once $2^r>D$, the support copies have separation at least $2^r-D$,
   and their labelled syndrome weights add exactly.
3. On the support of an arbitrary $Q$, join two input terms if their
   syndrome images share a nonzero check. Each image has diameter at
   most $2a$. A shortest path of distinct input terms can span at most
   $2a\operatorname{wt}(Q)$. If this is smaller than $2^r-D$, restricting
   $Q$ to the components touching one translated obstructed block
   constructs a preimage of that block alone, a contradiction.
4. Repeated multiplication by the dilated multiplier has at most
   $t$ translated copies at each step. Induction bounds $\operatorname{wt}(E_r)$
   and linearity computes its exact syndrome. The lower and upper
   exponential estimates give the logarithmic $\Theta$ bound by
   absorbing the fixed logarithmic constants into eventual linear
   bounds.

## Falsifier

A witness satisfying Definition 2.4 and a level $r$ violating the
constructed syndrome or upper bound would disprove the first
quantitative statement. A finite preimage with $2^r>D$ violating the
lower bound would disprove the full-fiber strengthening. The Lean
theorems exclude both.

## Evidence

- `SeparatedSyndrome.separated_preimage_bound` gives the graph argument over
  arbitrary finitely supported inputs and additive commutative monoid
  coefficients.
- `WeightBounds.remark_2_11_bounds` gives the exact syndrome and both
  quantitative inequalities. `WeightBounds.weight_lower_exponential`
  gives the eventual uniform lower bound.
- `LogWeight.log_weight_isTheta_of_witness` gives the per-witness
  comparison, and `LogWeight.remark_2_11_log_weight` supplies the
  existential conclusion.
- The accepted compiler reports give the eight public theorems the
  axiom closure `[propext, Classical.choice, Quot.sound]`. The
  three corresponding frozen modules contain their declaration inventories.
- The §3.9 source-binding obligations remain tracked in
  [#40602](https://github.com/the-omega-institute/trureturing/issues/40602).

## Triage

`theorem`. The existential reading of Remark 2.11 is proved in the
published infinite-lattice setting with labelled finite support.

### What the settlement shows

The connecting-component restriction provides an exponential lower bound
on every finite preimage, including arbitrary kernel corrections.
The exponential upper bound belongs to the explicit Appendix C family.
At small levels, translated syndrome copies can overlap and cancel.
The uniform energy bound holds throughout, and the exact count after
separation follows from the same proof. The lower bound includes
zero-diameter check patterns. The growth statement leaves the exact
asymptotic base or ratio, fixed periodic quotients, and code distance
open.

## ASSUMED-UNVERIFIED

The registered literature search has the coverage limits recorded in
#40588, including restricted MathDB and Semantic Scholar queries and
unverified Google Scholar coverage.
