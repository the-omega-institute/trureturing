---
slug: gerling-2026-multiorbital-orbital-converse
bibkey: gerling2026multiorbital
doi: null
url: https://arxiv.org/html/2609.01866v5
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/Chromatic/GerlingMultiorbitalOrbitalRefutation.result
---

# The multiorbital-to-orbital converse

## Problem

Melanie Gerling asks whether equality of the two multiorbital polynomials
$F_{\Gamma_1}(G)=F_{\Gamma_2}(G)$ implies equality of the orbital polynomials
$OP_{\Gamma_1,G}=OP_{\Gamma_2,G}$. The finite group $G$ is common to the
two actions. Definition 3.8 takes $G\leq\operatorname{Aut}(\Gamma_i)$.
The **Introduction** and **Conclusion** pose the same implication.
[Introduction](https://arxiv.org/html/2609.01866v5#S1) ·
[Definition 3.8](https://arxiv.org/html/2609.01866v5#S3.Thmtheorem8) ·
[Conclusion](https://arxiv.org/html/2609.01866v5#Sx1.p7.2)

Lean labels each finite simple graph by `Fin n` and lists each undirected
edge once. `GraphAction` requires a homomorphism that preserves adjacency,
and `claim` requires it to be injective. Its antecedent and conclusion are
equalities in `Polynomial (Polynomial ℚ)`. [Issue #24209](https://github.com/the-omega-institute/trureturing/issues/24209)

## Motivation

The orbital average weights each group element uniformly. The subgroup sum
changes those weights according to the subgroups that contain the element.

## Gap

Issue #24209 gives a distinct 59-vertex star construction. The public
48-vertex release and the 242-vertex Lean proof give other solutions to the
same implication.
[Issue #24209](https://github.com/the-omega-institute/trureturing/issues/24209) ·
[48-vertex release](https://github.com/pmaster/open-math-agents/releases/tag/arxiv-2609.01866-v2) ·
[242-vertex proof](https://github.com/lefttosolve2/open-math-agents/pull/49684)

## Route

A generator of $C_{20}$ fixes the center and rotates disjoint leaf blocks.
For block lengths $1,2,4,5,10,20$, the respective multiplicities are
$(6,2,5,3,1,0)$ and $(0,15,0,1,0,1)$. They give 55 leaves in each
action. Both generators have order 20 and have respectively seven and one
fixed vertices, counting the center. An equivariant bijection would
preserve that number.

| Element order | 1 | 2 | 4 | 5 | 10 | 20 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Leaf cycles, first action | 55 | 45 | 33 | 35 | 25 | 17 |
| Leaf cycles, second action | 55 | 45 | 25 | 35 | 33 | 17 |
| Total multiorbital weight | 21/10 | 9/10 | 3/5 | 7/5 | 3/5 | 2/5 |
| Total orbital weight | 1/20 | 1/20 | 1/10 | 1/5 | 1/5 | 2/5 |

A shift by $k$ positions in a block of length $\ell$ gives
$\gcd(k,\ell)$ cycles. The quotient has one center and one leaf per
leaf cycle. There are no loops because the center is fixed and no leaf
cycle contains it. The quotient with $m$ leaves has polynomial
$P_m(x,y)=(x-y)x^m+y(x-1)^m$, by conditioning on whether the center
color is among the $y$ proper colors.

For each divisor $d$ of 20 there are $\varphi(d)$ elements of order
$d$. Each belongs to the unique subgroup of order $h$ exactly when
$d\mid h$. This yields total multiorbital weight
$\varphi(d)\sum_{d\mid h\mid20}1/h$ and total orbital weight
$\varphi(d)/20$.

## Falsifier

The equal multiorbital weights at orders 4 and 10 cancel the exchange
of $P_{33}$ and $P_{25}$. Subtracting the second orbital polynomial
from the first gives $(P_{25}-P_{33})/10$, which is
$-1{,}711{,}276{,}032$ at $(x,y)=(2,0)$.

## Evidence

The settling declaration is `result : ¬ claim`. It uses the finite actions,
the all-palette quotient polynomial formula, exact subgroup weighting,
and a rational evaluation of the orbital difference. The same palette
and quotient conventions are used in the order-two collision file.
[Lean source](../D5/S3/Combinatorics/Graph/Chromatic/GerlingMultiorbitalOrbitalRefutation.lean)

## Triage

### What the settlement shows

The single polynomial $F_{\Gamma}(G)$ can lose information carried
by the uniform full-group average even on a fixed connected star. For
the trivial group $F=OP$. For the entire family $K\mapsto F_{\Gamma}(K)$,
finite-poset Möbius inversion on the subgroup lattice recovers all of the
orbital averages. Gerling's example separates the invariants in the other
direction. The order-two collision in this repository has both polynomial
equalities and addresses completeness.
[Gerling v5](https://arxiv.org/html/2609.01866v5#S1) ·
[Order-two collision](https://github.com/the-omega-institute/trureturing/pull/35083)

## ASSUMED-UNVERIFIED

Priority and minimality for the 56-vertex construction remain unverified.
