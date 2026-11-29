---
slug: petkovic-2026-countable-non-finitely-generated-c0-stability
bibkey: petkovic2026cohomology
doi: null
url: https://arxiv.org/abs/2607.11171v1
triage: theorem
motivation_gids:
  - D5/S1/Dynamics/OrbitClosure/BoundedRealCocycle.bounded_iff_existsUnique_transfer
---

# Finite image is not necessary for countable-group C0 cohomological stability

## Problem

Boris Petković, *Classification of some cohomologically C0-stable continuous
group actions on metric spaces*, arXiv:2607.11171v1, Section 7, final question
(1), “Non-finitely generated groups,” asks, with mathematical notation
rendered inline:

> Theorem A uses finite generation through the word metric and through the finiteness of the set of subgroups of bounded index. For a countable, non-finitely generated G (e.g. G=Q), Z1(alpha) carries the topology of uniform convergence on each g. Does the stability still holds if and only if the acting group has finite image?

This dossier anchors exactly that universal finite-image criterion. The
Introduction fixes a compact metric space X and real continuous functions
with their uniform norm. Definition 2.1 defines all continuous cocycles by

    c(gh)(x) = c(g)(alpha(h)(x)) + c(h)(x)

for every g,h,x, defines `delta(alpha,u)(g)(x)=u(alpha(g)(x))-u(x)` for
u in C(X,R), and defines B(alpha) as its image. Definition 2.3 defines
stability as closedness of B(alpha) in Z1(alpha). The question's topology
is the subspace topology from the product over all g of C(X,R) with its
usual uniform norm; convergence is uniform in x separately for each g.
There is no bound on the entire group-indexed cocycle.

The formal `claim : Prop` quantifies G and X in Lean Type 0: for every
countable group G that is not finitely generated, every nonempty compact
metrizable topological space X, and every homomorphism alpha:G to
Homeomorph(X,X), C0Stable(alpha) is equivalent to finiteness of its image.
The theorem is literally `result : Not claim`. The exhibited nonempty
witness also contradicts the unrestricted criterion over all countable
groups. Empty X supplies no counterexample: its homeomorphism group and
its cocycle and coboundary spaces each have one element. The generic
`two_point_transfer` has independent universes for G and X and permits
empty X; the closed claim has the explicit Type-0 and nonempty scope above.

The full prospective event and its fixed forecasts were preregistered in
[#35563, comment 7246918716](https://github.com/the-omega-institute/trureturing/issues/35563#issuecomment-7246918716).
The source identity and definition locators are recorded in the
[literature note](../Library/Topology/petkovic2026cohomology.md).

## Motivation

The source's Theorem A characterizes stability by finite image for finitely
generated groups. Its last question asks whether countability suffices
when the finite-generator norm is replaced by uniform convergence at each
group coordinate. This separates a global property of the action's image
from the geometry of each individual orbit. The frozen bounded-real-cocycle
theorem in `motivation_gids` concerns continuous transfer recovery under
minimality and an all-elements bound at one point; those assumptions are
not imposed on the present action or on its cocycles.

## Gap

The primary v1 text explicitly poses the question. The following bounded
current-status readings were made at 2026-11-29T00:55:46Z:

- `https://arxiv.org/abs/2607.11171` returned HTTP 200; its submission history
  displayed only v1, submitted 2026-07-13T07:10:06Z.
- The arXiv API query `all:"cohomological stability" AND (all:actions OR
  all:groups)`, sorted by last update descending, returned 16 results. The
  latest 12 titles and abstracts were read. The source was the second
  result, still v1 with update 2026-07-13T07:10:06Z. The only newer result
  was 2609.15419v5, updated 2026-11-23T14:12:42Z, on integral cohomology of
  classical Artin groups. None of these 12 abstracts supplied a settlement
  of this countable-action question.
- The public preregistration issue's body and comments were read. Its
  earlier capped followup query missed the known paper, Google supplied a
  JavaScript redirect, and Bing RSS supplied unrelated results. Those
  reported routes supply no exclusion of later solutions and were not
  independently rerun.

`not-found-in-searched-scope`. The primary Introduction, Definitions 2.1
and 2.3, Theorem A and final Section 7 questions were read directly. The
abstract search is a finite status reading, not a citation-graph search or
a proof of continuing worldwide openness, originality or priority.

## Route

Write F2 for ZMod 2 with its discrete topology. Take

    G = Multiplicative ((N ->_0 F2) × F2),
    X = (N -> F2) × F2.

The space X has the actual product topology and is nonempty, compact and
metrizable. The group is countable, infinite and abelian of exponent two.
Finite generation would make it finite by the pinned Mathlib theorem
`CommGroup.finite_of_fg_isMulTorsion`, contradicting the injection of N
given by single-coordinate supported elements.

For g=(v,e), define

    pairing(v,y) = sum_n v(n)*y(n),
    character(g,y) = e + pairing(v,y),
    shear(g)(y,b) = (y, b + character(g,y)).

The sum is over the actual finite support of v. It is continuous in y,
and character is additive in g for every y. Each shear is continuous and
is its own inverse. `shearHomeomorph(g)` uses this same shear as both
forward and inverse map; `action` is the resulting homomorphism into
Homeomorph(X,X). These maps give the actual correspondence to the source's
action, not an unrelated sequence operator. Evaluation at y=0 determines
e, and evaluation at coordinate unit vectors determines every v(n), so
`action` is injective and has infinite image.

The element h=`flipElement`=(0,1) sends (y,b) to (y,b+1) and fixes no point.
For all g,x, alpha(g)(x) is either x or alpha(h)(x). Every orbit therefore
has exactly two points although the whole image is infinite.

For every c in the full Z1(alpha), set the one continuous function

    u = -(1/2) c(h).

The cocycle equation gives c(1)(x)=0, and c(g)(x)=0 whenever g fixes x,
because g squared is the identity. If alpha(g)(x)=alpha(h)(x), then hg
fixes x. Combining its zero cocycle value with
`c(h)(alpha(h)(x))=-c(h)(x)` yields the same transfer equation for every g,x:

    c(g)(x) = u(alpha(g)(x)) - u(x).

The same transfer satisfies the exact equality
`norm(u) = (1/2)*norm(c(h))`: the pinned `norm_smul` gives
`norm(u) = abs(-1/2)*norm(c(h))`, and `abs(-1/2)=1/2`.
This equality implies the corresponding upper bound for that identical u.
The identical operator delta consequently has B(alpha)=Z1(alpha), so its
image is the whole cocycle space and is closed in the required product topology.
`faithful_infinite_image_vanishing` contains all these stronger witness
clauses; `result` applies them to negate the literal criterion.

## Falsifier

The settlement would miss the source if it used a chosen cocycle family,
a group-coordinate boundedness assumption, pointwise convergence in x,
an arbitrary operator in place of delta, finite image inferred from finite
orbits, or an empty space. The displayed construction and formal statement
use every continuous real cocycle, one common transfer for all g,x, the
same actual homeomorphism action and coboundary operator, uniform-norm
function spaces, and a nonempty compact metrizable X. Its image is faithful
and infinite while every orbit has two points. Failure of any such
identification would invalidate the claimed correspondence; the paper's
example group Q is not identified with this exponent-two group.

## Evidence

The mathematical source is
`D5/S1/Dynamics/OrbitClosure/CountableCocycleRefutation.lean`; its typed
exposition is the corresponding Blueprint Scribe source. Its public
mathematical results are `two_point_transfer`,
`faithful_infinite_image_vanishing` and the literal `result : Not claim`.
The symbolic action, transfer and refutation are repository-derived;
Petković supplies the question, definitions and finitely generated
comparison theorem. The paper is not credited with this counterexample.

The mathematical verification uses the pinned official Mathlib backend.
No strict backend replay or separate theorem about Q is asserted.

## Triage

Tier 1: a named published paper-end question. The admission basis is
`open-problem-resolution`, with computational utility
`certified-instance` / `refutes`. Every manually authored proof is
`bind-only`; the helpers have actual consumers on the path to the single
settlement result. No nonbinding escape witness or ordinary new general
theorem credit is claimed.

- **Proved in the mathematical source:** the actual faithful infinite-image
  action has exponent two, two-point orbits, a nowhere-fixed common flip,
  the unrestricted common-transfer formula and exact norm equality, and B=Z1
  with C0 stability. The literal universal countable non-finitely-generated
  criterion is negated. Thus even a uniform bound of two on individual
  orbit sizes does not force finite global image in this class.
- **Source-attested boundary:** Theorem A retains finite generation. The
  question itself identifies the finite word metric and the finite number
  of bounded-index subgroups as uses of that assumption. This witness lies
  outside Theorem A; the source's finitely generated theorem is not refuted.
  Restoring its original hypotheses returns to that source theorem, not a
  new theorem of this settlement.
- **Unresolved here:** the specific case G=Q, a full classification for
  countable groups, and additional hypotheses weaker than finite generation
  that could recover the criterion. No such proposed strengthening is
  promoted to a proved conclusion.
- **Adjacent source questions remain outside this result:** Section 7
  item (2) concerns flows and topological groups; item (3) points to
  Questions 5.2 and 5.3 on closure of coboundaries and invariant measures;
  item (4) asks quantitative distortion estimates; item (5) asks for smooth
  Conjecture 7.5, including singular non-SDC examples. This two-point
  compact action establishes none of those conclusions. No source theorem
  depending on an affirmative answer to item (1) was found in the directly
  read scope; no exhaustive dependency audit of all later literature is
  claimed.

## ASSUMED-UNVERIFIED

The bounded version and abstract readings do not establish exhaustive
current literature absence, worldwide novelty or publication priority.
The remaining four API results, full texts of the other search results,
citation graphs and unindexed work were not checked. Earlier followup
search limits are reported from the public issue, not independently
reproduced. The source's adjacent questions and smooth results are not
formalized or settled by this module. The Type-0 closed claim is not
advertised as a universe-polymorphic universal statement. No new strict
backend replay, algorithmic complexity bound or physical interpretation
is asserted.
