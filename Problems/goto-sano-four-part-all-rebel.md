---
slug: goto-sano-four-part-all-rebel
bibkey: gotosano2026fashion
doi: 10.48550/arXiv.2612.25267
url: https://arxiv.org/abs/2612.25267v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Coloring/PaintThreshold
---

# Three actions on four equal parts in the Goto–Sano fashion game

## Problem

Goto and Sano write, “For the rebel type function, Proposition 3.14 gives
a lower bound, and the value is known only for \(k\ge m\), for complete
graphs, for cocktail party graphs, and for \(K_{s,\ldots,s}\) when \(k\)
divides \(m\) or \(k=2\).” This dossier targets the case \(m=4\), \(k=3\)
on \(K_{s,s,s,s}\) with \(s\ge1\), all vertices rebels, and every action
profile allowed. Determine the exact minimum maximum same-action defect
and hence the exact maximum minimum utility.
[§4, printed p. 11](https://arxiv.org/pdf/2612.25267v1#page=11) · [#45120](https://github.com/the-omega-institute/trureturing/issues/45120)

## Motivation

Equal parts give common degree \(3s\). The source's payoff definition
therefore gives utility \(3s-2b\) at a vertex of same-action defect \(b\).
Optimizing the instance utility amounts to finding an exact threshold
for an ordinary three-coloring. The paint threshold is a separate
repository example of matching coloring bounds.
[Source definitions, printed p. 1](https://arxiv.org/pdf/2612.25267v1#page=1) · [PaintThreshold](../D5/S3/Combinatorics/Graph/Coloring/PaintThreshold.lean)

## Gap

The complete graph at \(s=1\) and the cocktail party graph at \(s=2\)
are covered by the source's listed cases. Proposition 3.14 gives a utility lower bound of \(s\) here by assigning
whole parts to actions. The split coloring below attains the exact value,
which equals that lower bound at \(s=3\) and exceeds it for \(s\ge4\). The matching lower
bound must apply to every assignment, including ones with uneven color
counts or unused colors.
[§4, printed p. 11](https://arxiv.org/pdf/2612.25267v1#page=11)

## Route

Write a four-by-three matrix of color counts. In an occupied cell its
defect is the column sum outside that row. Under the contrary assumption
\(4d<3s\), each row and column has at least two occupied cells. For a
column with mass \(M\) and support size \(r\), summing the occupied-cell
bounds gives \((r-1)M\le rd\). For \(r=2,3,4\) this implies
\(6M+2rd\le16d\). The three column masses sum to \(4s\) and their support
sizes sum to at least eight, forcing \(3s\le4d\).
[Lan–Lin, Lemma 2.1](https://arxiv.org/pdf/2106.07398v1#page=4)

For the split coloring constructed here, set \(h=\lceil3s/4\rceil\). Use color 0 for \(h\) vertices of each of the
first two parts and color 1 for \(h\) vertices of each of the other two
parts. Give the remaining vertices color 2. The occupied-cell defects
are \(h\) for primary-color vertices and \(3(s-h)\le h\) for
color-2 vertices when present. For \(s>0\), a primary-color vertex
attains \(h\).

## Falsifier

A size \(s\) and bound \(d\) with a coloring of maximum defect at most
\(d\) and \(3s>4d\), or with \(3s\le4d\) and no such coloring, would
falsify the threshold. At \(s>0\), a strictly better minimum utility
or failure to attain the asserted utility would falsify the optimum.

## Evidence

The Lean theorem uses Mathlib's \(\mathrm{Fin}(4)\times\mathrm{Fin}(s)\)
complete equipartite graph and all maps to \(\mathrm{Fin}(3)\).
Adding one to the color index identifies these maps with the published
action profiles. For each natural \(d\), a profile with all defects at
most \(d\) exists exactly when \(3s\le4d\). For \(s>0\), the set of
attained minimum integer utilities has greatest element
\(3s-2\lceil3s/4\rceil\).
[Lean theorem](../D5/S3/Combinatorics/Graph/Coloring/GotoSanoFourPartThreshold.lean) · [Published definitions](https://arxiv.org/pdf/2612.25267v1#page=1)

## Triage

The exact ordinary defect is \(\lceil3s/4\rceil\). At \(s\ge4\) this is
strictly below \(s\), the specialization of Goddard and Xu's fractional
defect conjecture. Assign each vertex its ordinary color with weight one in the fractional
model. Neighbor overlap then equals the ordinary same-color indicator,
so the fractional optimum lies strictly below the conjectured value for
these instances. The exact fractional optimum remains outside this result. The
Lean threshold also holds at \(s=0\), with the utility optimum asserted
for positive \(s\).
[Goddard–Xu, definition, printed p. 1](https://arxiv.org/pdf/1702.01442v2#page=1) · [Conjecture 2, printed p. 8](https://arxiv.org/pdf/1702.01442v2#page=8)

## ASSUMED-UNVERIFIED

The bounded literature comparison covers the pinned Goto–Sano, Lan–Lin
and Goddard–Xu preprints and local graph-coloring sources. Citation-forward
coverage and priority beyond these sources are unverified.
