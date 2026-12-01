---
slug: cameron-vinod-kumar-remark-10-9
bibkey: cameronvinodkumar2026graphstopological
doi: 10.48550/arXiv.2610.14783
url: https://arxiv.org/html/2610.14783v1
triage: theorem
motivation_gids:
  - D5/S3/Topology/Separation/CameronVinodKumar.remark_10_9
---

# Cameron–Vinod Kumar Remark 10.9

## Problem

Peter J. Cameron and Vinod Kumar P. B. ask in [Remark 10.9 of *Graphs on
topological spaces*](https://arxiv.org/html/2610.14783v1#S10.Thmtheorem9)
whether some countable topological space has inseparability graph
isomorphic to the Rado graph. Adjacency in the inseparability graph means
that two distinct points have intersecting neighborhoods for every choice
of one neighborhood of each point.

## Motivation

The rational-ray construction in the remark has additional isolated
vertices. An exact realization requires a graph isomorphism on the entire
topological carrier. Equality of the two graphs on Nat supplies that
isomorphism by the identity.

## Gap

The extra neighborhood-intersection witnesses can be chosen from an
independent sequence of vertices already in the binary Rado graph. The
result quantifies over an actual topology on Nat, proves that it is T1 and
second countable, and gives both whole-carrier graph equality and an
isomorphism. It proves the finite extension property for the realized
graph, including fresh witnesses for all disjoint finite demands.

## Route

Assign a distinct bit coordinate to each nonedge. The opposite subbasic
sides contain their respective endpoints and late members of the
independent sequence selected by that bit. They are disjoint and have
no cross edges. The subbasic requirements from two adjacent points are
therefore compatible. A prescribed finite bit pattern gives an existing
sequence vertex meeting the combined requirements and escaping all the
finitely many excluded singletons. Singleton complements give T1 and
countability of the subbasis gives second countability.

## Falsifier

Any additional vertices, an equality restricted to a proper subgraph,
opposite sides with a shared point or a cross edge, or a missing finite
extension case would invalidate the claimed correspondence.

## Evidence

The exact mathematical settlement is recorded in [issue #37087](https://github.com/the-omega-institute/trureturing/issues/37087#issuecomment-7299690826).
The publication theorem matches the approved source statement by Lean
definitional equality. The scratch Mathlib build reports the endpoint's
axioms as `propext`, `Classical.choice` and `Quot.sound`.

The registration reads `(inseparabilityGraph t).Adj` at the positive
adjacency clause of the finite extension property. The source law keeps
the same topology, separation and countability conditions, graph equality,
isomorphism, freshness and negative adjacency clause. The bridge is
`Iff.rfl`. The constant-false readout fails for `P = {0}` and `Q = ∅`,
which witnesses variation and sensitivity for the single role with no
anchors. The edge `0–1` distinguishes the theorem's topology from the
discrete topology and witnesses dependence on the topology.

The native inspector reports `declared_validated` with a
`source-equivalence` certificate for `remark_10_9`. The selected occurrence
is under seven binders, with the topology at state binder 0.

- Theorem statement ID `sha256:21da57b59177e942fbc0d9d515fd199d26da18156fd000d9541e15fcbee0ce7a`
- Native source type identity `6f1ed2e8d8d693a8e2858ee0d8d0e7b76723feb997c0794011cd332b3b957f0b`
- Positive occurrence identity `2f0df080ede388a5880a83c1bc7c6b41250fdeb160975c5eb386542956db86d3`
- Certificate evidence reference `516e673c408867759b512101aac65ec76c9b3f120b1c5a9ea59431723f0abe25`

## Triage

Tier 1 external question. The admission basis is
`open-problem-resolution`. The proof supplies the whole-carrier
topology by constructing compatible neighborhood intersections from
vertices of the graph itself. The preregistration records the literature
screen and exact completion criterion in [issue #37087](https://github.com/the-omega-institute/trureturing/issues/37087).

## ASSUMED-UNVERIFIED

The registration records the continuation as unknown. Stage B resolution
emission and verification at the integration head await the canonical
Stage A freeze.
