---
slug: boros-et-al-2026-double-clique-dual-question-6
bibkey: boros2026conformality
doi: 10.1016/j.disc.2025.114657
url: https://arxiv.org/abs/2405.10789v2
triage: theorem
motivation_gids:
  - D5/S3/ConceptDynamics/Gluing/NonconformalCliqueObstruction
---

# Boros et al., Question 6 on the double clique-dual

## Problem

> Is there a graph $G$ such that $G^{cc}$ is isomorphic to $G$ but not equal to it?

The source takes graphs to be finite, simple and undirected with a
nonempty vertex set. The clique-dual $G^c$ uses the same labels and
joins two distinct vertices exactly when both occur in an
inclusion-minimal set meeting every inclusion-maximal clique of $G$.
The second dual applies that operation to $G^c$.
[Section 3.1](https://arxiv.org/html/2405.10789v2#S3.SS1) ·
[Section 9, Question 6](https://arxiv.org/html/2405.10789v2#Thmquestion6)

## Motivation

Conformalization relates a hyperedge family to the cliques reconstructed
from its pairs. The frozen clique obstruction gives another instance
where pairwise data and the underlying family carry different
information. Question 6 asks what two rounds of clique-dualization can
preserve up to relabeling.
[Frozen clique obstruction](../D5/S3/ConceptDynamics/Gluing/NonconformalCliqueObstruction.lean)

## Gap

The example gives both iterations' hypergraph data. To answer Question 6
from it, one must exhibit a single bijection carrying the initial edge
set to the double dual and exhibit a pair whose adjacency differs under
the original labeling.

## Route

Use the initial 21 edges of Example 8.4 on labels 0 through 8. The two
rounds have 10 and 13 maximal cliques, and 11 and 8 minimal clique
transversals, respectively. The original-only edges are
$\{4,6\},\{5,6\},\{6,7\}$. The double-dual-only edges are
$\{1,4\},\{1,3\},\{1,7\}$. The permutation $(1\ 6)(3\ 5)$
preserves the family of common edges and sends the three original-only
edges to the latter three edges in that order.
[Example 8.4](https://arxiv.org/html/2405.10789v2#S8.Thmtheorem4)

## Falsifier

A mismatch in either computed hypergraph family, failure of the
adjacency equivalence on a pair under the permutation, or presence of
edge $\{4,6\}$ in the double dual would invalidate the corresponding
step of this witness proof.

## Evidence

The Lean proposition expresses both conclusions for one simple graph on
$\mathrm{Fin}(n+1)$ for an existential natural number $n$. It uses
$n=8$. The proof checks the source families from the clique and
transversal definitions, then checks adjacency under the permutation
and the labeled edge difference.
[Candidate Lean source](../D5/S3/Combinatorics/Graph/CliqueDual/BorosQuestionSix.lean) ·
[Source note](../Library/SetFamilies/boros2026conformality.md) ·
[Issue #45638](https://github.com/the-omega-institute/trureturing/issues/45638)

## Triage

Tier 1. The numbered paper-end question asks for existence, and the
source's nine-vertex example supplies a witness once the relabeling and
edge difference are checked.

## ASSUMED-UNVERIFIED

The bounded prior-work screen inspected the original preprint, its
revision, the journal version, the authors' companion, and later
conformality and upper clique transversal literature. In that scope it
found no explicit affirmative answer or relabeling for Example 8.4.
The OpenAlex citation-list endpoint was rate-limited. Priority beyond
the inspected sources is unverified.
[Companion](https://arxiv.org/abs/2309.00098v4) ·
[Schirneck](https://arxiv.org/abs/2603.06402v1) ·
[Gollin et al.](https://arxiv.org/abs/2610.04917v2) ·
[OpenAlex](https://openalex.org/W4412458371)
