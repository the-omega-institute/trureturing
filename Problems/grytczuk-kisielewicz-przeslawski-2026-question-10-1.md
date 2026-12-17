---
slug: grytczuk-kisielewicz-przeslawski-2026-question-10-1
bibkey: grytczukkisielewiczprzeslawski2026cubetilings
doi: 10.48550/arXiv.2611.12239
url: https://arxiv.org/html/2611.12239v1#S10.Thmtheorem1
triage: window
motivation_gids:
  - D5/S3/Arith/Lattices/KisielewiczFleetWinners
---

# Local face partitions and the window shift

## Problem

> Which partitions of \(\mathscr K_d\) into partitions of \(K_d\) arise as
> \(\{\Pi_a^T:a\in K_d+z\}\) from a discrete cube tiling? How does this
> collection depend on \(z\) when \(T\) is not a lattice?

[Grytczuk–Kisielewicz–Przesławski, Question 10.1](https://arxiv.org/html/2611.12239v1#S10.Thmtheorem1) · [Registered formulation](https://github.com/the-omega-institute/trureturing/issues/45186)

## Motivation

The unindexed collection forgets the point labels of the partitions in one
window. Its realizability and its response to shifting the window are both
questions about the actual faces, with sign convention
\(F_y=K_d\cap(K_d-y)\).

## Gap

The paper states shift independence for lattice tilings. The converse
characterizes a translate of a lattice. The question's general wording about
dependence also allows questions about jointly prescribing collections at
several shifts, which remain open in this formulation.

## Route

Use \(b-y=c-w\) to test consistency of a proposed labeling. Extend the
origin indicator periodically using its modulo-four values. The cover-count
identity \(C(3)=C(2)-C(1)+C(0)\) extends coverage coordinate by coordinate.
For rigidity, project a nearest-neighbor path onto the tile origins. The
projected steps have each coordinate in \([-2,2]\), and constancy of the
same-block relation forces each such step to be a global period.

## Falsifier

The finite criterion would fail for a compatible labeling lacking a
realization, or for an actual window with no compatible labeling. Rigidity
would fail for a tiling with equal collections at all shifts whose origins
fail to be a coset.

## Evidence

`CubeTilingWindows.compatibleLabeling_iff_realizable` characterizes single
windows exactly. `compatible_unique_periodic` gives uniqueness with a fixed
labeling at zero among tilings whose period subgroup contains \(4\mathbb Z^d\).
Kisielewicz's Proposition 2.3(a,b) supplies prior periodic realization via
the fleet code. [arXiv:2611.09844v1](https://arxiv.org/html/2611.09844v1#S2.Thmtheorem3)

`CubeTilingWindows.windowPartition_eq_iff` compares any two shifts of one
given tiling. `windowPartition_constant_iff_coset` gives the new converse
and identifies the common period subgroup of the origin set and remainder
map. Its index is \(2^d\). A coset can exclude the origin and still have
constant windows.

## Triage

The single-window characterization and the stated dependence tests hold
in every finite dimension, including zero. For a tiling whose origins
do not form a full-rank lattice coset, some two shifts have distinct collections.
The predicate “\(T\) is not a lattice” in the source also admits proper
translates of lattices, for which every pair of collections agrees.

## ASSUMED-UNVERIFIED

Publication priority for the rigidity converse beyond the literature
search documented in the registered question is unverified.
