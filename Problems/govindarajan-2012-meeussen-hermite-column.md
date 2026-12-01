---
slug: govindarajan-2012-meeussen-hermite-column
bibkey: govindarajan2012higher
doi: 10.1016/j.jcta.2012.11.005
url: https://arxiv.org/pdf/1203.4419v1#page=18
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.result
---

# Meeussen’s first beta column

## Problem

The pinned preprint arXiv:1203.4419v1, printed p. 17 and PDF p. 18, states

> Conjecture 3.3 (Meeussen) \(\beta_{n,0}=H_n(\frac12)\),
> where \(H_n(x)\) is the n-th Hermite polynomial.

For natural m,r, let A_m(r) count finite coordinatewise lower ideals in
\(\mathbb N^r\) containing the origin and all labelled unit vectors, with
exactly m additional nodes. Equation (3.1), printed p. 16 and PDF p. 17,
defines the coefficients of the polynomial \(2^m m! A_m(r)\) by
\(\alpha_{m,z}=[r^{2m-z}]2^m m! A_m(r)\) for \(0\le z\le 2m\), with
zero extension beyond the row. Equation (3.4) defines

\[
\beta_{n,0} = \sum_{m=0}^{n}(-1)^{m+n}\binom{n}{m}\alpha_{m,n}.
\]

The target includes every natural n. The physicists Hermite convention is
\(H_0=1,\ H_1=2x,\ H_{n+2}=2xH_{n+1}-2(n+1)H_n\).

[Exact preregistration #37598](https://github.com/the-omega-institute/trureturing/issues/37598)
· [Source](https://arxiv.org/pdf/1203.4419v1#page=18)
· [Definitions](https://arxiv.org/pdf/1203.4419v1#page=17).

## Route

Multisets of labelled axes are order-isomorphic to the actual coordinate
vectors. Removing the origin and unit vectors gives extra ideals.
Fix the downward closure K of the degree-at-least-three nodes. Every
remaining extra is a freely chosen quadratic node. With p nodes, b
quadratic nodes and t active axes in K, the contribution of each
full-support labelled K to A_m(r) is
\(\binom rt\binom{\binom{r+1}2-b}{m-p}\). For r<t the first factor vanishes.

For every active axis i there is a triple i,j,k contained in a higher
node. The three pair-incidence vectors satisfy
\(v_{ij}+v_{ik}-v_{jk}=2e_i\), including repetitions. The span contains
all independent active coordinate vectors, so b≥t. A nonempty skeleton
has an additional higher node and hence p>t.

After normalization, a contribution is

\[
\frac{2^p(m)_{\underline p}}{t!}(r)_{\underline t}
\prod_{i=0}^{m-p-1}(r^2+r-2(b+i)).
\]

Reverse the product at its degree bound. The deficit-d coefficient of
the reversed quadratic product has forward differences zero above order d.
Its top difference satisfies the Hermite recurrence, by the discrete
product rule applied to the affine factor b+q.

Gregory-Newton expansion writes that deficit coefficient in the binomial
basis through degree d. Multiplication by the falling factorial and shift
of the argument raise the order by at most p, including m<p where the
factor vanishes. A nonempty skeleton has additional deficit 2p-t, so its
contribution to the nth column has difference order at most n-p+t<n.
The finite nth inverse binomial transform therefore annihilates all such
contributions. The empty skeleton remains and proves the actual beta
recurrence with its two initial values.

## Evidence

The source modules in `D5/S3/Combinatorics/MeeussenHermite` contain the
coordinatewise model, finite fiber equivalence, exact support relabelling,
loop/triangle inequality, coefficient difference bounds, actual polynomial
evaluation and the literal inverse transform. The declaration
`D5/S3/Combinatorics/MeeussenHermite/RowPolynomial.result` proves the complete
published identity. The companion `beta_recurrence` states the recurrence
on the actual column, and `alpha_boundaries` establishes all three boundary
conventions of (3.1).

The scoped Lean report for all five mathematical modules gives only
`Classical.choice`, `Quot.sound`, and `propext` in their axiom closures.
The exact result statement identity is
`sha256:0086c244969ef008fdb1f174d84efc63a053f6fb91cca94a16e949c1455f9c0f`.

## Registration boundary

The dependent-family registration of `RowPolynomial.result` in its
Reg mirror has a validated current scoped binding certificate. It observes
the actual beta column on natural indices, changes the whole family to the
constant-zero family to falsify the law, and witnesses observation
dependence at indices 0 and 2. The continuation is open.

Individual registrations of the supporting theorems remain incomplete,
with #37598 as the local handoff locator. The missing evidence is typed
source reconstruction, lawful enrolled readout selection, variation,
sensitivity and actual observational dependence for the following separate
source statements.

- IdealCount — `mem_skeleton`, `mem_quadratics`, `card_quadratics`,
  `skeletonFiber_card`, `nodeOrderIso_degree`, `degree_bound`,
  `finite_idealCount`, `mem_skeletons`, `idealCount_sum`.
  These require bindings to multiset membership, finite-fiber count or
  degree and cardinality observations in their stated telescopes.
- SupportBound — `activeAxes_le_forced`, `activeAxes_lt_card`.
  These require the skeleton-dependent axis and node count readouts.
- LabelledCount — `labelledCount_formula`.
  This requires the two-index actual finite-count readout.
- CoefficientDifferences — `deficit_zero`, `deficit_diff_zero`,
  `topDifference_step`, `topDifference_hermite`,
  `shifted_deficit_diff_zero`.
  These require the coefficient or iterated-difference family with its
  exclusion, deficit, shift and order parameters.
- RowPolynomial — `rowTerm_eval`, `rowPolynomial_eval`,
  `rowPolynomial_degree`, `beta_recurrence`, `alpha_boundaries`.
  These require the actual polynomial evaluation and coefficient
  families, including the fixed and shifted index occurrences.

The primary identity and its mathematical proof chain are complete.
Individual supporting-theorem registration and independent review
remain pending.

## Admission and scope

The exact labelled counting and difference cancellation are mathematical
content on the proof path. The resolution is a uniform theorem admitted
under the named external open-problem route in #37598. Utility is none,
as these statements concern all indices and dimensions.

Conjecture 3.1 on alpha integrality, including prior counting via
degree-two edges and loops, is related work. The Principia proof audit for
MathDB 323219 leaves Conjecture 3.3 outside its result.
[Related issue #22384](https://github.com/the-omega-institute/trureturing/issues/22384).
The pinned preprint target is complete. The 2013 journal text and exhaustive
literature priority remain unverified.
