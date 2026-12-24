---
slug: teimoori-faal-2026-b-restricted-clique-real-stability-necessity
bibkey: teimoorifaal2026brestricted
doi: 10.48550/arXiv.2602.24151
url: https://arxiv.org/abs/2602.24151v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/CliquePolynomial/FaalStability.result
---

# Faal's Open Problem 1 on necessity of connectivity and chordality

## Problem

H. Teimoori Faal asks in Section 7, Open Problem 1, of *A Bivariate B-Restricted Clique Polynomial: From Local Neighborhoods to Global Expansion*, arXiv:2602.24151v1:

> Necessity of Conditions: Are the conditions of r-connectivity and chordality also necessary?

The question is interpreted for stability at a specified mark $B$, with the $K_{r+3}$ exclusion retained. The claim is the disjunction of two universal implications, each ranging over all positive $r$, finite simple $K_{r+3}$-free graphs, and marks $B$ for which $C_B$ is real stable, with one asserting that $r$-connectivity implies chordality and the other asserting that chordality implies $r$-connectivity.

The polynomial is the literal clique sum

$$C_B(G;x,y)=\sum_{K\subseteq V(G),\ K\text{ clique}}x^{|K|}y^{|K\cap B|},$$

including the empty clique. Real stability means that the polynomial is not identically zero and has no zero with $\operatorname{Im}(x)>0$ and $\operatorname{Im}(y)>0$. [Source, p. 18](https://arxiv.org/pdf/2602.24151v1#page=18)

## Motivation

The theorem `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalStability.result` refutes the disjunction of the two proposed necessities. The classification `D5/S3/Combinatorics/Graph/CliquePolynomial/FaalStability.realStable_C_B_iff` supplies the stability checks for the counterexamples.

## Gap

[Preregistration #41996](https://github.com/the-omega-institute/trureturing/issues/41996) records this first question, its source and bounded literature checks. The dossier covers the necessity question only.

## Route

For a finite graph and mark $B$, set $p(x)=C_B(G;x,i)$. The empty clique gives $p(0)=1$, and singleton cliques give $\operatorname{Im}p'(0)=|B|$. The logarithmic derivative at zero is the sum of $-1/\rho$ over the roots counted with multiplicity. Each summand has imaginary part $\operatorname{Im}\rho/|\rho|^2$. Thus a nonempty mark forces a root in the upper half-plane. With an empty mark the polynomial is independent of $y$ and has real coefficients, so upper-half-plane nonvanishing is equivalent to real-rootedness.

At $r=2$, the unmarked four-cycle is $2$-connected and $K_5$-free and has a chordless cycle. Its clique polynomial is $1+4x+4x^2=(1+2x)^2$, so it is real stable while failing chordality.

At $r=1$, the unmarked edgeless graph on two vertices is chordal and $K_4$-free and fails $1$-connectivity. Its clique polynomial is $1+2x$, so it is real stable. These two examples refute the universal disjunction.

## Falsifier

A failure of either counterexample's stated connectivity, chordality, clique exclusion or real-stability property would invalidate the refutation. The graph predicates use vertex-deletion connectivity, the cycle-and-chord formulation of chordality and Mathlib clique-freeness.

## Evidence

`D5/S3/Combinatorics/Graph/CliquePolynomial/FaalStability.result : ¬ claim` is the frozen kernel-checked refutation. It uses $r=2$ for the chordality counterexample and $r=1$ for the connectivity counterexample. Its axiom closure is contained in $\{\mathrm{propext},\mathrm{Classical.choice},\mathrm{Quot.sound}\}$.

## Triage

### What the settlement shows

- `FaalStability.result` refutes each proposed necessity for a specified mark. The two fixed values of $r$ suffice to refute the implications quantified over all positive $r$.
- `FaalStability.realStable_C_B_iff` shows that a nonempty mark cannot be stable. Stability for the empty mark is equivalent to real-rootedness of the ordinary clique polynomial.
- The source's claimed sufficiency theorem for arbitrary marks is contradicted by the complete graph with every vertex marked, whose polynomial is $(1+xy)^{r+1}$ and vanishes at $(i,i)$. This deduction is separate from the necessity refutation.

## ASSUMED-UNVERIFIED

Publication priority outside the bounded literature scope recorded in #41996 is unverified. The counterexample to the source's sufficiency theorem is a deduction from the classification and the displayed clique sum.
