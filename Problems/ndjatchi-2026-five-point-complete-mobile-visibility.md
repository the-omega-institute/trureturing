---
slug: ndjatchi-2026-five-point-complete-mobile-visibility
bibkey: ndjatchi2026mobilevisibility
doi: 10.48550/arXiv.2612.29284
url: https://arxiv.org/abs/2612.29284v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/MutualVisibility/SegmentDisjointnessComparison.result
---

# Completely mobile mutual visibility of five-point segment graphs

## Problem

Section 8(4), p. 19, asks to study completely mobile visibility, “in which every robot must visit every vertex.” The preregistered specialization takes five distinct points in the real plane with no three collinear. The target is exactly four robots on every such segment disjointness graph, with a universal upper bound for all natural robot counts.
[Source, p. 19](https://arxiv.org/pdf/2612.29284v1#page=19) · [Issue #46337](https://github.com/the-omega-institute/trureturing/issues/46337)

## Motivation

The frozen comparison result establishes incomparability of ordinary mobile visibility with outer and dual visibility using two five-point configurations. Its ordinary coverage condition requires the union of occupied sets to contain every vertex. Complete mobility additionally requires each fixed label to visit every vertex.
[Existing comparison](../D5/S3/Combinatorics/Graph/MutualVisibility/SegmentDisjointnessComparison.lean)

## Formal statement

| Source clause | Lean counterpart |
| --- | --- |
| Arbitrary five distinct real points, no collinear triple | `p : PointIndex → RPoint` with `PointIndex = Fin 5`, `hp : Function.Injective p`, and `hcol` excluding collinearity for every triple of distinct indices |
| Actual closed segments and disjointness | `GeometricSegment p` and `geometricSegmentGraph p` |
| Fixed robot identity and vacancy | `LegalMove` changes one label along an edge to a vertex vacant before the move and fixes the other labels |
| Mutual visibility | `LabelVisible` asks for an ambient shortest walk between every distinct pair of labels avoiding every other label |
| Valid finite trace | `FullyCoveringTrace` includes its launch, has legal consecutive moves and injective mutually visible configurations |
| Individual coverage | `∀ (i : L) (v : V), ∃ s ∈ trace, s i = v` |
| Labeled maximum | `HasFullyCoveringTrace (Fin 4) (geometricSegmentGraph p)` and `∀ k : Nat, HasFullyCoveringTrace (Fin k) (geometricSegmentGraph p) → k ≤ 4` |
| Ordinary maximum | Some `S : Finset (GeometricSegment p)` satisfies `VisibilityIsoTransfer.Mobile (geometricSegmentGraph p) S` and `S.card = 4`. Every such mobile set has `S.card ≤ 4`. |

The source graph has the actual sets of points constituting the closed segments as vertices. Shared endpoints count as intersection.

## Route

The proof uses orientation signs on the ten increasing triples of five points. Noncollinearity makes all determinants nonzero. The affine and Plücker sign conditions hold for the actual orientation table. The finite coverage certificate checks that every table satisfying these conditions matches one of three rational-coordinate representatives up to a point permutation and a global sign reversal.

The three representatives use
$A=((0,0),(1,1),(2,4),(3,9),(4,16))$,
$B=((0,0),(0,3),(1,1),(1,2),(3,1))$ and
$C=((0,0),(4,0),(4,4),(0,4),(1,2))$.
The segment indices 0 through 9 correspond to the pairs
$01,02,03,04,12,13,14,23,24,34$.

| Representative | Edges |
| --- | --- |
| A | 07,08,09,19,24,34,35,37,49,67 |
| B | 07,08,09,15,16,19,26,28,34,35,37,49,58,67 |
| C | 07,08,09,19,24,26,28,34,35,37,49,67 |

The geometry bridge extends the sign match to all ordered distinct triples, treats shared endpoints explicitly and uses the disjointness criterion for the remaining pairs. The point permutation induces a permutation of unordered endpoint pairs. Bijective enumeration of actual closed segments composes this indexed graph isomorphism with the geometric one.

The labeled certificates replay four-robot traces on the three graphs. Their soundness checks injectivity at every state, vacancy and stationary labels on each edge move, ambient shortest-path visibility and each label's coverage of all ten vertices. The graph isomorphism transports every state pointwise while preserving labels, lengths of shortest walks, vacancy, and coverage.

For the upper bound, enumerate the ordinary mutual-visibility masks of cardinality at least five. A slide stays in its cardinality layer. On A the unique large visible mask is isolated and misses vertices. On B the large visible masks lie in slide-closed components, each omitting a vertex from its collective coverage. On C no large visible mask exists. The ordinary-mobile bound transports to every actual segment graph. For a positive number of labels, projecting a fully covering trace to its occupied sets gives an ordinary mobile sequence. The launch has cardinality `k` by injectivity. Its occupied set at `k = 4` gives the ordinary witness, and the ordinary bound gives the labeled bound for positive `k`. The zero-label bound follows directly.

## Falsifier

A necessary sign table with no representative match, an incorrect disjointness correspondence, a collision, an illegal labeled move, a pair with no unobstructed host geodesic or a missing label-vertex visit would defeat the respective proof obligation. An ordinary mobile starting set of cardinality at least five on any representative would defeat the upper-bound route.

## Evidence

The terminal declaration is `CompleteMobileFivePoint.result` with GID
`D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint.result`.
`VisibilityGeometry.FiveOrderTypes.classifyGeometricSegmentGraph` supplies
the isomorphism. `CompleteMobileTransport.ofCertificate` imports
`CompleteMobileCertificate.completeA`, `completeB`, and `completeC` into
labeled traces, and `CompleteMobileTransport.fullyCoveringTrace_map`
transports the selected trace to the actual segment graph.
`CompleteMobileUpper.card_le_four_of_iso` gives the ordinary upper bound,
and `CompleteMobileTransport.FullyCoveringTrace.toOrdinaryMobile` projects
a trace with a label to an ordinary mobile witness.
[Lean source](../D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint.lean) ·
[Source note and verified locator](../Library/GraphMetrics/ndjatchi2026mobilevisibility.md#verified-locator)

## Triage

The directly compiled endpoint has generality I and gives both exact
maxima for the preregistered five-point specialization of §8(4). The
four-label witness is existential in the launch configuration. The
checker instance named by the endpoint is
`D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint/LabeledCertificate.completeA`.
[Issue #46337](https://github.com/the-omega-institute/trureturing/issues/46337)

## ASSUMED-UNVERIFIED

The terminal declaration has a validated source-equivalence registration.
Supporting declarations still require their own registrations.
Publication priority outside the checked literature and repository material remains unverified.
[Supporting registrations #46348](https://github.com/the-omega-institute/trureturing/issues/46348)
