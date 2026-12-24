---
slug: moutsinas-2021-democracy-balance-equivalence
bibkey: moutsinas2021hierarchy
doi: 10.1038/s41598-021-93161-4
url: https://arxiv.org/abs/1908.04358v4
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/HierarchyDemocracyRefutation.result
---

# Democracy coefficients and balance

## Problem

G. Moutsinas, C. Shuaib, W. Guo and S. Jarvis state the second bullet of
Conjecture 3.6 on p. 9 of arXiv v4 and p. 5 of the journal version.

> Let G be a weakly connected directed graph. Then the following are true:
> [...]
> ηf(G) = ηb(G) = 1 if and only if the graph is balanced.

The graph has a finite vertex set, nonnegative real adjacency weights, a
zero diagonal and positive entries precisely on its arcs. For every pair
of forward and backward levels in the minimum-norm least-squares sense of
Definition 3.1, the two coefficients of Definition 3.2 equal one if and
only if the weighted in-degree equals the weighted out-degree at every
vertex. Section 3 identifies backward quantities with forward quantities
on the transpose. Its variational definition gives backward levels via the
out-degree Laplacian Λ, in agreement with the journal's formula
γ = Λ⁺δ. The sentence below Definition 3.1 in the arXiv v4 prints
γ = L⁺δ. [arXiv v4, §3](https://arxiv.org/pdf/1908.04358v4#page=5) ·
[Journal PDF](https://www.nature.com/articles/s41598-021-93161-4.pdf)

## Motivation

Lemma 3.5 establishes the implication from balance to coefficients equal
to one. The converse would characterize balance using two scalar global
metrics. The frozen first-bullet counterexample
`D5/S3/Combinatorics/Graph/HierarchyDemocracyRefutation.result` develops the
same definitions and motivates checking this distinct equivalence.

## Gap

The preregistration fixes the second-bullet scope and the weighted
counterexample. The earlier repository result concerns the forward
inequality of the first bullet. [#41838](https://github.com/the-omega-institute/trureturing/issues/41838)
· [#11800](https://github.com/the-omega-institute/trureturing/issues/11800)
· [PR #11809](https://github.com/the-omega-institute/trureturing/pull/11809)

The bounded literature search found the second bullet in the arXiv v4,
the journal version and the Research Square preprint. Crossref listed no
linked correction for the journal DOI. Section 3 of the published follow-up
*How circular is a directed network?* discusses the upstream and downstream
measures and develops a separate circularity index. The follow-up and the
other citing texts inspected from the Semantic Scholar citation records
yielded no proof or refutation of the exact second-bullet equivalence.
[Research Square](https://www.researchsquare.com/article/rs-228903/v1)
· [Crossref record](https://api.crossref.org/works/10.1038/s41598-021-93161-4)
· [Published follow-up](https://wrap.warwick.ac.uk/id/eprint/201540/1/rsos.251228.pdf)
· [Citation records](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1038/s41598-021-93161-4/citations?limit=100&fields=title,year,externalIds)

## Route

Take A = [[0,7,1],[6,0,0],[0,1,0]] and g = (7,7,-14)/6, with rows as
sources and vertices 0, 1 and 2. The arcs 0→1 and 0→2 establish weak
connectivity, and the cycle 0→2→1→0 also gives strong connectivity. The
weighted in-degree vector is (6,8,1) and the weighted out-degree vector is
(8,6,1).

For B equal to A or its transpose, write d for its in-degree vector and
M = (diag d - B)ᵀ. For A the residual M g - d is (-6,-9/2,-9/2).
For the transpose it is (-9/2,-6,-9/2). Both satisfy
Mᵀ(M g - d) = 0. Consequently for every x,

‖M x - d‖² = ‖M g - d‖² + ‖M(x - g)‖².

The coordinate equations M(x-g)=0 force x-g constant. Because the sum of
g is zero, a constant shift by c adds 3c² to the squared norm. Thus g is
the minimum-norm residual minimizer for both B.

The total arc weight is 15 in either orientation, so the paper's weighted
mean is defined on this witness. The forward weighted contributions are
−7/2 on 0→2 and 7/2 on 2→1, with zero contributions on the other arcs.
The transpose reverses their signs. Both numerators are zero, so both
democracy coefficients equal one. Vertex 0 has different weighted in- and
out-degrees, contradicting the conjectured converse.

## Falsifier

The witness depends on nonnegative real weights, permitted antiparallel
arcs, the arc-weighted mean, and the minimum-norm choice of levels.
Failure of orthogonality, the constant nullspace claim, either zero
weighted sum, weak connectivity or the degree mismatch would invalidate
the witness. The argument uses the source's positively weighted simple
directed graph model, which allows antiparallel arcs.

## Evidence

Exact rational arithmetic gives the stated degree vectors, residual
vectors, zero normal-equation vectors, zero weighted numerators and total
weight 15. The two nullspaces follow from the first and third rows of the
forward operator and the second and third rows of the transposed operator.
The staged Lean module imports the existing hierarchy definitions and
encodes the whole equivalence as `claim : Prop`. Lean 4.35.0 compiled the
exact claim and counterexample proof in a scratch build with warnings
treated as errors. The compiled declaration has the literal type
`result : ¬ claim`. Its axiom closure is exactly `propext`,
`Classical.choice`, and `Quot.sound`.

## Triage

Tier 1 named conjecture. Issue #41838 preregisters the second-bullet
target. The proposed admission basis is `open-problem-resolution` with
utility `kind=certified-instance` and `basis=refutes`.

The scratch Lean proof shows that the two equalities can hold on an
unbalanced graph. The paper's Lemma 3.5 establishes the implication from
balance to both equalities.

In the witness calculation, the two vertices with a degree mismatch have
the same level. Their contributions to the forward numerator (d−δ)·g
cancel, where d and δ are the weighted in- and out-degree vectors. The
witness uses unequal weights and an antiparallel pair. The versions
restricted to unweighted or oriented graphs are outside this settlement.

## ASSUMED-UNVERIFIED

Worldwide priority and independent answers outside the sources listed in
Gap remain unverified. The verification reported in Evidence covers the
scratch Lean module. The governed report, Scribe emission and deposit
provide the evidence for canonical publication and first freeze.
