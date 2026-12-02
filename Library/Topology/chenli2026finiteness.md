---
bibkey: chenli2026finiteness
authors: Jian Chen and Yi Li
year: 2026
title: The finiteness of L2 Dolbeault cohomology groups
doi: 10.48550/arXiv.2611.33696
url: https://arxiv.org/abs/2611.33696v1
claim: Theorems 3.2 and 1.4 use common finite-dimensional errors and a bounded exact-limit criterion to bound algebraic codimension.
strata_touched:
  - D5/S3/Topology/ProperFieldErrorCodimension
license: citation-only
triage: anchor
---

Theorem 3.2 of the pinned first version, also presented as Theorem 1.4,
concerns a closed linear operator between Hilbert spaces and approximating
operators indexed by the full interval `(0,1]`. One fixed map from `C^N`
provides the common error directions at each parameter. Each datum has its
own bound on the ambient norms of its approximate solutions, uniform over
the parameter. Coefficients need no bound. The exact-limit premise allows
varying norm-convergent data and every decreasing parameter sequence tending
to zero. The paper concludes codimension at most `N` and closed range.

`ProperFieldErrorCodimension.finite_error_codimension` formalizes the
algebraic cancellation argument over any proper normed scalar field. Its
normed source spaces need no completeness, its targets are algebraic
modules, and the limiting subspace is algebraic. Normalizing a nonzero
kernel vector by a scalar coordinate attaining its maximum norm replaces
the real normalization used for complex scalars. Properness makes the unit
sphere of the finite scalar power compact. A subsequential limiting relation
and the exact-limit premise give the quotient dimension bound, including
actual finite dimensionality and `N=0`.

For the paper's continuum parameters, restrict to `epsilon_n=1/(n+1)`.
Every strictly increasing subsequence gives a decreasing sequence tending
to zero. A domain that is an algebraic subspace of a normed ambient space
uses the inherited ambient norm. Taking the limiting subspace to be the
range of the original operator yields the two algebraic quotient conclusions.
The formal result does not assert the paper's separate closed-range,
closed-operator, Hilbert-space, geometric or PDE conclusions. The
proper-field generalization is an extension of this argument, with no
literature novelty claim.

The dimension bound is attained for every proper normed field and every
natural `N` by `F=K^N`, zero limiting subspace, zero source spaces, and
identity datum and error maps. The solve witnesses are zero source vectors
and error coefficients `-f`; exact solutions force the varying data to
vanish. This includes zero dimensions and zero spaces.

## Verified locator

The paper DOI is [10.48550/arXiv.2611.33696](https://doi.org/10.48550/arXiv.2611.33696).
The pinned source is [arXiv:2611.33696v1](https://arxiv.org/abs/2611.33696v1),
Theorem 3.2, also stated as Theorem 1.4. These locators identify the
finite-error criterion for a closed complex-linear operator between Hilbert
spaces. The proper-field extension is repository-derived; the paper's
separate closed-range conclusion is outside the formal statement.
