---
slug: chouikha-2026-cyclicity-indicator
bibkey: chouikha2026cyclicpolygons
doi: 10.48550/arXiv.2611.36157
url: https://arxiv.org/abs/2611.36157v1
triage: theorem
motivation_gids:
  - D5/S3/Geometry/Polygons/ChouikhaPentagonRefutation.result
---

# Chouikha’s cyclicity indicator is refuted

## Problem

Abd Raouf Chouikha asks in section 5 whether “the inequality $\phi^0_n \le \phi_n$ for a n-gon $\Pi_n$ serves as an indicator for $\Pi_n$ to be cyclic.” Read as a sufficient condition for cyclicity, the prose would require $\phi_n<\phi^0_n$ for noncyclic polygons. The next display allows equality and asks whether noncyclicity implies $\phi_n\le\phi^0_n$. The preregistered Lean claim formalizes the display with strict convexity in boundary order imposed. The strictly convex witness belongs to the paper’s class of planar polygons and satisfies $\phi_n>\phi^0_n$, so it refutes both formulations. [Source, p. 16](https://arxiv.org/pdf/2611.36157v1#page=16) · [Preregistration #38084](https://github.com/the-omega-institute/trureturing/issues/38084)

| Source clause | Formal counterpart |
| --- | --- |
| Planar $n$-gon, $n\ge 3$ | $\mathrm{Fin}\,n\to\mathbb R\times\mathbb R$, with successor modulo $n$ and a natural-number lower bound in `claim`. |
| Formal restriction to strict convexity in boundary order | `StrictlyConvexBoundary` requires injectivity and a common strict sign for the determinants of every directed edge against the nonincident vertices. Either sign is allowed. |
| Noncyclicity | `¬ Cyclic v` excludes a common center and radius for all Euclidean distances to the vertices. |
| Area, side lengths and perimeter | `area` is the absolute cyclic shoelace sum divided by two. `side` is the Euclidean distance between successive vertices and `perimeter` is their sum. |
| Pseudo-area and quotient | `pseudoArea` is $(L^2/4)\sqrt{\prod_i(1-2a_i/L)}$ and `ratio` is $A/P$. |
| Regular reference | `regularReference` uses $1/[n\tan(\pi/n)(1-2/n)^{n/2}]$, with a real exponent. |
| §5 display asking whether noncyclicity implies $\phi_n\le\phi^0_n$ | `claim` uses this weak inequality on the strictly convex domain. |
| §5 prose asking whether $\phi_n^0\le\phi_n$ suffices for cyclicity | Its contrapositive gives $\phi_n<\phi_n^0$ for noncyclic polygons. The witness has $\phi_n>\phi_n^0$ and refutes this formulation as well. |

[Equations (1) and (2), p. 2](https://arxiv.org/pdf/2611.36157v1#page=2) · [Library note](../Library/Convexity/chouikha2026cyclicpolygons.md)

## Motivation

The quotient compares the area with a function of the side lengths alone. The proposed regular threshold would let this quotient certify cyclicity.

## Gap

The tier-one literature screen on issue #38084 checked the versioned paper, targeted arXiv and Crossref searches, and the author's earlier paper. It found no published settlement in that scope. Literature completeness is **ASSUMED-UNVERIFIED**. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/38084) · [Earlier article](https://doi.org/10.1016/S0019-3577(00)87902-1)

## Route

Take the vertices $(-1,-1),(1,-1),(1,1),(0,17/12),(-1,1)$ in that order. The minima over nonincident vertices for the five directed-edge determinants are $4,2,5/6,5/6,2$. Equality of the first three squared distances forces center $(0,0)$ and squared radius $2$. The fourth squared distance is $289/144$.

The side lengths are $2,2,13/12,13/12,2$, the perimeter is $49/6$, and the area is $53/12$. The product in the pseudo-area is $(25/49)^3(36/49)^2$, with square root $4500/16807$. Thus $P_5=125/28$ and $\phi_5=371/375$.

Mathlib's $\cos(\pi/5)$ identity gives $\tan^2(\pi/5)=5-2\sqrt5$. The regular reference is positive and its square is $125/[243(5-2\sqrt5)]$. Since $161^2-5\cdot72^2=1$, this square is strictly below $4500/4617$, which is strictly below $(371/375)^2$.

## Falsifier

The witness must satisfy strict boundary order and exclude every common circle. The comparison must use the exact regular reference from equation (2). The determinant bounds, squared-distance contradiction and exact trigonometric comparison verify these three obligations. Both quotient denominators are positive on the instance used in the comparison.

## Evidence

The Lean declaration `result` has type $\neg\mathrm{claim}$. Its utility is `certified-instance` with `basis=refutes`, and its admission basis is `open-problem-resolution` under #38084. The designated refutation theorem is the only public theorem and qualifies for the §3.9 registration exemption. [Lean source](../D5/S3/Geometry/Polygons/ChouikhaPentagonRefutation.lean) · [Blueprint Scribe](../Blueprint/D5/S3/Geometry/Polygons/ChouikhaPentagonRefutation.scribe.cs)

## Triage

- **Proved in Lean.** The regular threshold fails within strictly convex pentagons. The roof vertex preserves strict boundary convexity while breaking the common circle, and the ratio remains strictly above the threshold.
- **Consequence of the exact witness.** The same pentagon defeats the threshold for any broader polygon class containing all strictly convex pentagons. Both versions of the indicator, with a strict or weak threshold, fail on this witness.
- **Source scope.** The refutation concerns the implication from noncyclicity. The forward inequalities restricted to cyclic polygons retain their original scope. [Source, pp. 2–3](https://arxiv.org/pdf/2611.36157v1#page=2)
- **Open in this dossier.** The exact range of ratios for noncyclic strictly convex pentagons and the classification of counterexamples are undetermined.

## ASSUMED-UNVERIFIED

The literature screen is bounded to the sources and searches recorded in the preregistration. [Issue #38084](https://github.com/the-omega-institute/trureturing/issues/38084)
