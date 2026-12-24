---
slug: guo-zhang-2025-question-2-laplacian-gap
bibkey: guozhang2025projectiveplanes
doi: 10.48550/arXiv.2509.06247
url: https://arxiv.org/abs/2509.06247v2
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.two_positive_iff_listed
---

# Guo–Zhang Question 2 on the unnormalized Laplacian gap

## Problem

> Are the finite projective planes the extremal graphs of the spectral gap from the average of eigenvalues with respect to the graph unnormalized Laplacian?

For a finite connected simple graph $G$, write $L_G=D_G-A_G$,
$\mu_G=\operatorname{tr}(L_G)/|V(G)|=2|E(G)|/|V(G)|$, and
$\gamma(G)=\min_{\lambda\in\sigma_{\mathbb R}(L_G)}|\lambda-\mu_G|$.
The trace sums eigenvalues with multiplicity. Lean tests the universal
affirmative comparison on connected balanced bipartite graphs with matching
vertex, edge and side counts. This class is contained in the connected simple
graphs. [Question 2, §4, p. 19](https://arxiv.org/pdf/2509.06247v2#page=19) ·
[Preregistration #45078](https://github.com/the-omega-institute/trureturing/issues/45078)

## Motivation

The incidence eigenvalues in Proposition 2 and the shift by $q+1$ give
the plane's exact gap. Bounding a competing gap also requires an interval
exclusion and an eigenvalue that attains the bound. The frozen distance
inertia theorem supplies a related use of quadratic forms to control a
graph matrix spectrum. [Proposition 2, p. 5](https://arxiv.org/pdf/2509.06247v2#page=5) ·
[Distance inertia](../D5/S3/Combinatorics/Graph/SpectralBounds/SchmidtTuraThresholdInertia.lean)

## Gap

The connected regular-class bound follows from Theorem 1 by shifting the
adjacency spectrum. The broader comparison allows irregular competitors
with the same mean degree. [Theorem 1, p. 2](https://arxiv.org/pdf/2509.06247v2#page=2)

## Route

At order five the plane has 31 points and 31 lines, 186 incidences, and
mean eigenvalue 6. The competitor has a $K_{6,6}$ core and 25 peripheral
vertices on each side. Peripheral vertex $i$ is adjacent to opposite core
vertices $i,i+1,i+2\bmod 6$. The competitor is connected, with 31 vertices
on each side and $36+50\cdot3=186$ edges.

The peripheral Laplacian block is $3I$. Every core vertex has at least 12
peripheral neighbors, so its block is bounded below by $12I$ in quadratic-form
order. The two block equations for an eigenvalue in $(3,12)$ force both
parts of an eigenvector to vanish. Two peripheral vertices on the same
side, indexed 0 and 6, have identical neighbors. The difference of their
coordinate vectors is a Laplacian eigenvector at 3. With center 6, the
competitor's attained gap is $3$, exceeding the plane's attained gap $\sqrt5$.

## Falsifier

An eigenvalue strictly between 3 and 9, a missing eigenvalue at 3, or a
mismatch in connectedness, the balanced bipartitions, or either graph count
would defeat the order-five witness. The order-five plane is realized by
cyclic incidence on 31 labels using the difference set
$\{0,1,3,8,12,18\}$.

## Evidence

The Lean module defines the real spectral comparison and proves its literal
negation using the concrete plane. The checked comparison applies to
every plane of order five and supplies both attained gaps, both connected
balanced bipartite conditions, and all matched counts. [Lean source](../D5/S3/Combinatorics/Graph/SpectralBounds/GuoZhangLaplacianGapRefutation.lean) ·
[Source note](../Library/LinearAlgebra/guozhang2025projectiveplanes.md)

## Triage

Question 2 has a negative answer, witnessed at order five by `D5/S3/Combinatorics/Graph/SpectralBounds/GuoZhangLaplacianGapRefutation.result`.

### Uniform family

For an
arbitrary $q\ge 5$, the proposed competitor uses $d=q+1$ core vertices and
$q^2$ peripheral vertices on each side. It uses cyclic attachments of
lengths $r=\lfloor d/2\rfloor$ on the left and $s=d-r$ on the right.
The first remaining Lean obligation is the uniform count of cyclic
attachments at peripheral and core vertices. The target counts give degree
$r$ or $s$ at each peripheral vertex and at least $(q-1)r$ or $(q-1)s$
peripheral neighbors at each core vertex. The identity $q^2=(q-1)d+1$
suggests counting the $q-1$ complete cycles before handling the extra
starting residue. These counts feed the
matched-count and connectivity proofs and the bounds $sI$ on the
peripheral block and $(q-1)rI$ below the core block. The general block
exclusion lemma is available. The uniform construction still needs the
block hypotheses, the interval comparison $(q-1)r\ge d+r$, and a right-side
twin eigenvector at $s$ to establish the exact gap $r$ and its strict
comparison with $\sqrt q$.

## ASSUMED-UNVERIFIED

The preregistration records a bounded screen of arXiv, author records,
issues and repository results with no earlier matching settlement found.
Publication priority beyond that search remains unverified.
[Preregistration #45078](https://github.com/the-omega-institute/trureturing/issues/45078)
