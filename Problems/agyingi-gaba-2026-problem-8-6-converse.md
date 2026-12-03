---
slug: agyingi-gaba-2026-problem-8-6-converse
bibkey: agyingigaba2026problem86
doi: null
url: https://arxiv.org/html/2611.32417v1#S8.Thmtheorem6
triage: theorem
motivation_gids:
  - D5/S3/Topology/QuasiMetric/AgyingiGaba86.problem8_6_converse_false
---

# The fixed-set admissibility converse in Agyingi–Gaba Problem 8.6

## Problem

Let \((X,d)\) be a bounded \(q\)-hyperconvex \(T_0\) quasi-metric space with specialization order \(x\le_d y\) defined by \(d(x,y)=0\). For every nonexpansive self-map, does closure of its fixed set under arbitrary ambient suprema and infima, including the empty cases, imply that the fixed set is an intersection of ambient double balls? A double ball has one center and two independently chosen nonnegative real radii. [Problem 8.6](https://arxiv.org/html/2611.32417v1#S8.Thmtheorem6)

## Motivation

Problem 8.6 asks for a characterization and singles out this converse. Proposition 3.11 supplies closure of a nonempty \(q\)-admissible set under nonempty bounded ambient meets and joins. Example 4.9 supplies a fixed set in the directed square which also contains the ambient top and bottom. [Proposition 3.11](https://arxiv.org/html/2611.32417v1#S3.Thmtheorem11) · [Example 4.9](https://arxiv.org/html/2611.32417v1#S4.Thmtheorem9)

## Gap

Ambient meets and joins control where lattice operations land. Admissibility requires that for each point outside the fixed set, some ambient double ball contains the entire fixed set and omits that point.

## Route

Use \(X=[0,1]^2\) with \(d(x,y)=\max_{i=1,2}\max\{x_i-y_i,0\}\). The metric and arbitrary-family clauses are supplied by `D5/S3/Topology/QuasiMetric/AgyingiGaba82.problem8_2` at ordinal two, by identifying the coordinate supremum with the maximum of the two entries. Its specialization order is the coordinatewise order. Coordinate swap is a directed isometry and its fixed set is the diagonal. The two coordinate images of every diagonal subset coincide, so its ambient infimum and supremum lie on the diagonal. This includes the empty subset.

## Falsifier

The fixed diagonal contains both opposite corners. For any ambient point \(z\), \(d(\bot,z)=d(z,\top)=0\). The triangle inequality gives \(d(c,z)\le d(c,\bot)\) and \(d(z,c)\le d(\top,c)\). Every double ball containing the diagonal therefore equals the whole square. Every candidate intersection, including the empty intersection, contains \((0,1)\), which is outside the diagonal.

## Evidence

`D5/S3/Topology/QuasiMetric/AgyingiGaba86.problem8_6_converse_false` proves the closed statement \(\neg\mathrm{Converse}\). It applies the universal implication in \(\mathrm{Converse}\) directly to the directed real square and coordinate swap in \(\mathrm{Type}_0\), then contradicts the resulting ambient \(q\)-admissibility of the diagonal.

An arbitrary indexed family can be represented by the subtype of triples \((c_j,r_j,s_j)\) in its range in \(X\times\mathbb R\times\mathbb R\). This subtype lies in \(\mathrm{Type}_0\) for the square. The surjection onto the range preserves the two independent radius conditions, the compatibility inequality for every ordered pair, and the intersection, including the empty case. One \(\mathrm{Type}_0\) counterexample suffices to disprove the universal implication in the source. [Problem 8.6](https://arxiv.org/html/2611.32417v1#S8.Thmtheorem6)

## Triage

### What the settlement shows

- **Further properties of the witness.** The ambient double-ball hull of the diagonal is the entire square. The distance formula bounds all distances by one and gives one from top to bottom. On the diagonal it reduces to \(\max\{t-u,0\}\), the directed unit interval distance. The retraction \((x_1,x_2)\mapsto(x_1,x_1)\) is nonexpansive because it keeps only the first term of the maximum. For any compatible family centered in the diagonal, retracting an ambient common ball point preserves both ball inequalities at every center. Thus the diagonal is itself \(q\)-hyperconvex.
- **Source result.** Proposition 3.11 gives the forward closure statement for nonempty bounded subsets. For example, when \(a\le_d b\) and \(M\) bounds all ambient distances, the order interval \([a,b]\) is the intersection of the double ball at \(a\) with radii \((0,M)\) and the double ball at \(b\) with radii \((M,0)\). Its nonempty ambient joins and meets lie in the interval. [Proposition 3.11](https://arxiv.org/html/2611.32417v1#S3.Thmtheorem11)
- **Open in this dossier.** The general characterization asked for in Problem 8.6 remains open here. The example excludes using ambient \(q\)-admissibility as a necessary condition for either fixed complete sublattices or \(q\)-hyperconvex complete subspaces. [Problem 8.6](https://arxiv.org/html/2611.32417v1#S8.Thmtheorem6)

## ASSUMED-UNVERIFIED

Publication priority beyond the bounded literature screen is unverified. [Problem record](https://github.com/the-omega-institute/trureturing/issues/36933)
