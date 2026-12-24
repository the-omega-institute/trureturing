---
slug: li-sun-yang-2026-nonbacktracking-kemeny
bibkey: lisunyang2026extremal
doi: 10.48550/arXiv.2612.12817
url: https://arxiv.org/pdf/2612.12817v1#page=22
triage: window
motivation_gids:
  - D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.tricyclic_extremal
  - D5/S3/Combinatorics/NonBacktracking/Tricyclic/Extremal.tricyclic_attainment
---

# Maximizing the directed-edge nonbacktracking Kemeny constant

## Problem

Li, Sun and Yang, §6, printed page 22, state:

> It would also be of interest to determine which connected simple graphs of prescribed order and minimum degree at least two maximize K_E^nb(G) for a fixed cyclomatic number greater than two.

For a finite connected simple graph on n vertices and m edges, the cyclomatic number is m − n + 1. The complete case addressed here is m = n + 2. The directed-edge kernel is (2.3). Its Kemeny constant in (2.4) averages first hitting times over both oriented-edge states uniformly, with zero self-hitting time. [Versioned paper](https://arxiv.org/pdf/2612.12817v1#page=22)

## Motivation

The source's bicyclic classification uses cycle barbells. The tricyclic case exhibits a different maximizing structure for large orders, with an additional shared hub and three cycle lengths as equal as possible. The theorem and explicit attainment are in the Extremal module.

## Gap

The source asks for all fixed cyclomatic numbers greater than two. [Preregistration #45761](https://github.com/the-omega-institute/trureturing/issues/45761) specifies the tricyclic prediction, sharp all-order inequalities and equality classification. Determining the maximizing graphs for cyclomatic numbers at least four remains open in this delivery.

## Route

Suppress degree-two strands and count the branch vertices and edges. The excess degree is four, so there are at most four branch vertices and six core edges. Classify the fifteen connected core multigraphs, keeping loops and parallel edge occurrences. Simplicity requires loop lengths at least three and at most one length-one edge in a parallel class. The actual strand equivalences preserve adjacency and the nonbacktracking transition.

The expanded-chain first-hit formula gives 2m(K + 1/2) as the homogeneous edge-length quadratic. Certified rational inverses supply its coefficients. A translated bound eliminates the fourteen nonhub cores at m ≥ 12, bridge transfers and integer balancing optimize the hub, and the six small-order cases reduce to a finite comparison with the same upper bound. Subdivision and reconstruction transport attainment and equality to graph isomorphism.

## Falsifier

An admissible graph of any order with a larger Kemeny constant than the stated value, an attaining graph outside the stated isomorphism class, or a failure of admissibility of a stated winner would falsify the tricyclic classification.

## Evidence

The compiled conclusions in `Extremal.tricyclic_extremal` and `Extremal.tricyclic_attainment` quantify over finite simple graphs and realize every admissible order. The edge count and minimum degree are explicit. For n < 4 the class is empty. At orders 4 through 9 the actual realizing graphs and constants are as follows.

| n | Maximum | Unique isomorphism class |
|---:|---:|---|
| 4 | 133/12 | Complete graph K₄ |
| 5 | 2741/210 | Two triangles sharing one vertex, with an edge joining one nonshared vertex of each |
| 6 | 769/48 | Two disjoint triangles, with edges from one vertex of the first to two vertices of the second |
| 7 | 302/15 | Triangle joined by a bridge to a degree-three vertex of a diamond (K₄ minus one edge) |
| 8 | 1151/50 | Four-cycle joined by a bridge to a degree-three vertex of a diamond |
| 9 | 611/22 | Three disjoint triangles, with bridges from the same vertex of one triangle to one vertex of each of the others |

For n ≥ 10 let m = n + 2, and let ε be zero if 3 divides n − 1 and one otherwise. The maximum is (55m² − 99m − 27 − 10ε)/(18m). The graph has three vertex-disjoint cycles of lengths at least three, summing to n − 1 and differing pairwise by at most one. Each has a single bridge to one new common hub.

## Triage

The tricyclic case is a complete classification and sharp maximum. The general published question is a window with the larger cyclomatic numbers unresolved.

### What the settlement shows

The graph-level first-hit identity and subdivision geometry apply to finite connected simple graphs of minimum degree at least two with a branch. The row classification, coefficient comparisons and equality witnesses are specific to excess degree four. The new result complements the source's bicyclic theorem. Its wider fixed-cyclomatic-number question and leading-asymptotics question remain open here.

## ASSUMED-UNVERIFIED

Full literature priority remains unverified. The literature screen recorded in #45761 found no exact tricyclic classification in the sources searched, with incomplete forward-citation coverage.
