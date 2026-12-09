---
slug: teimoori-faal-2026-b-restricted-clique-real-stability
bibkey: teimoorifaal2026brestricted
doi: 10.48550/arXiv.2602.24151
url: https://arxiv.org/abs/2602.24151v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/CliquePolynomial/FaalNonStable.result
---

# Faal's Open Problem 1 on real stability of restricted clique polynomials

## Problem

H. Teimoori Faal poses both questions in Section 7, Open Problem 1, of *A Bivariate B-Restricted Clique Polynomial: From Local Neighborhoods to Global Expansion*, arXiv:2602.24151v1. [Source, p. 18](https://arxiv.org/pdf/2602.24151v1#page=18)

> Necessity of Conditions: Are the conditions of r-connectivity and chordality also necessary? Is there an r-connected K_{r+3}-free non-chordal graph for which C_B(G;x,y) fails to be real-stable?

The polynomial of Definition 2.1 is the clique sum

$$C_B(G;x,y)=\sum_{K\subseteq V(G),\ K\text{ clique}}x^{|K|}y^{|K\cap B|},$$

including the empty clique. Remark 2.2 allows $B=\varnothing$, when this is the ordinary clique polynomial. Definition 2.4 requires a nonzero polynomial with no zero satisfying both $\operatorname{Im}(x)>0$ and $\operatorname{Im}(y)>0$. [Definitions and Remark 2.2, p. 4](https://arxiv.org/pdf/2602.24151v1#page=4)

The first question is interpreted for stability at a specified mark $B$, with the $K_{r+3}$ exclusion retained. Neither $r$-connectivity nor chordality is necessary, even in the presence of the other condition. The second question has a positive answer for every integer $r\geq1$.

## Motivation

The theorem `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalNonStable.result` gives a family with an explicit upper-half-plane zero for every positive $r$. To test necessity, one needs stable examples missing the proposed graph conditions. The same four-cycle has a stable polynomial with the empty mark and an unstable polynomial with a singleton mark.

## Gap

The first question calls for stable examples distinguishing the two graph conditions. It also motivates determining which marks can give stability on a finite graph. The bounded literature check for this question covers arXiv v1, the repository and its issues, and the OpenAlex record. [First-question preregistration #41996](https://github.com/the-omega-institute/trureturing/issues/41996) · [OpenAlex record](https://openalex.org/W7133207414)

The second question calls for unstable examples satisfying $r$-connectivity, clique exclusion and failure of chordality simultaneously. Its bounded literature check covers arXiv, OpenAlex, MathDB and the repository. [Second-question preregistration #14258](https://github.com/the-omega-institute/trureturing/issues/14258)

## Route

For the first question, set $p(x)=C_B(G;x,i)$. The empty clique gives $p(0)=1$, and singleton cliques give $\operatorname{Im}p'(0)=|B|$. Over $\mathbb C$, the logarithmic derivative at zero is $p'(0)/p(0)=\sum_\rho -1/\rho$ over the roots counted with multiplicity. Each summand has imaginary part $\operatorname{Im}\rho/|\rho|^2$. Thus a nonempty mark forces a root in the upper half-plane. With an empty mark the polynomial is independent of $y$ and has real coefficients, so conjugation shows that upper-half-plane nonvanishing is equivalent to real-rootedness. Its constant coefficient remains one.

At $r=2$, the unmarked four-cycle is $2$-connected and $K_5$-free and has a chordless cycle. Its clique polynomial is $1+4x+4x^2=(1+2x)^2$. At $r=1$, the unmarked edgeless graph on two vertices is chordal and $K_4$-free and fails $1$-connectivity. Its clique polynomial is $1+2x$. Both polynomials have only the root $-1/2$.

For the second question, put $a=\max(r-2,0)$, $G_r=K_a\vee C_4$, and $B=\{v_0\}$, with $v_0$ a cycle vertex. Cliques of a join split into cliques of the two factors, and

$$C_B(G_r;x,y)=(1+x)^a(1+2x)(1+x+xy).$$

The last factor vanishes at $(x,y)=(i,-1+i)$, whose two imaginary parts equal $1$. A remaining complete-graph vertex connects every surviving vertex after deletion. If all complete-graph vertices are deleted, fewer than $a+2$ total deletions remove at most one cycle vertex, and the remaining cycle is connected. This proves the required $r$-connectivity. Every clique has size at most $a+2<r+3$, and the cycle vertices induce a chordless four-cycle. For $r=1$ and $r=2$, $G_r=C_4$; the assertion concerns $r$-connectivity and makes no exact-connectivity claim.

## Falsifier

A stable polynomial with a nonempty mark, or a stable unmarked polynomial with a nonreal root, would contradict the classification. The first-question examples require the claimed stability and clique exclusion together with the asserted connectivity and chordality properties at $r=2$ and $r=1$. The second-question family requires all four of its properties for every $r\geq1$. The graph predicates use vertex deletion connectivity with $r<|V(G)|$, the cycle-and-chord formulation of chordality and Mathlib clique-freeness.

## Evidence

`D5/S3/Combinatorics/Graph/CliquePolynomial/FaalStability.realStable_C_B_iff` characterizes stability over every finite simple graph and every mark. `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalStability.result : ¬ claim` refutes the disjunction of the two universal necessity implications. It uses $r=2$ for the chordality counterexample and $r=1$ for the connectivity counterexample.

The frozen theorem `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalNonStable.result : claim` quantifies every natural $r\geq1$ and supplies the second-question family. Its axiom closure is contained in $\{\mathrm{propext},\mathrm{Classical.choice},\mathrm{Quot.sound}\}$. One Scribe resolution for the numbered problem includes `FaalNonStable.result` for the existence question and `FaalStability.result` for the necessity question.

## Triage

### What the settlement shows

- `FaalStability.result` disproves each necessity for a specified mark. The two fixed values of $r$ suffice to disprove the implications quantified over all positive $r$.
- `FaalStability.realStable_C_B_iff` makes stability at a specified nonempty mark impossible, so necessity restricted to such marks is vacuous. Stability for some mark is equivalent to stability for the empty mark. A graph with at least one vertex has a singleton mark at which stability fails, so stability for every mark forces the vertex set to be empty. The zero-vertex graph has only the empty mark and polynomial $1$ for that mark. It is chordal and fails $r$-connectivity for positive $r$ under the size convention above.
- `FaalNonStable.result` answers the unstable-existence question by the factor $1+x+xy$ of the marked four-cycle. Join multiplication preserves that factor throughout the family.
- Theorem 4.8 of the source asserts sufficiency for arbitrary marks. For every $r\geq1$, the graph $K_{r+1}$ is $r$-connected, chordal and $K_{r+3}$-free. With $B=V(G)$ its polynomial is $(1+xy)^{r+1}$, which vanishes at $(i,i)$. The classification gives a corresponding sufficient and necessary condition on the polynomial itself. A graph-theoretic description of which ordinary clique polynomials are real-rooted is a separate question. [Theorem 4.8, p. 8](https://arxiv.org/pdf/2602.24151v1#page=8)

## ASSUMED-UNVERIFIED

Publication priority outside the bounded literature scopes recorded in #41996 and #14258 is unverified. The graph-wide consequences and the counterexample to Theorem 4.8 are deductions in the dossier from the classification and the displayed clique sums.
