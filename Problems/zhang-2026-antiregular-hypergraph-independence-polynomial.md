---
slug: zhang-2026-antiregular-hypergraph-independence-polynomial
bibkey: zhang2023thresholdindependence
doi: 10.1016/j.dam.2025.07.017
url: https://arxiv.org/abs/2303.01024v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Hypergraphs/ZhangThresholdIndependenceRefutation.result
---

# Independence-polynomial uniqueness for antiregular hypergraphs

## Problem

Erchuan Zhang asks in §4, immediately before Example 3:

> The independence polynomials of antiregular graphs are unique within the
> family of threshold graphs, however, to the author’s best knowledge, it is
> not known whether the independence polynomials of antiregular k-hypergraphs
> are uniquely determined within the family of T2-threshold k-hypergraphs.

Section 5 repeats the question. The preregistered positive answer quantifies
over every integer $k \ge 3$ and every pair of finite $k$-uniform hypergraphs
$A,H$. If $A$ is antiregular, both $A$ and $H$ satisfy T2, and the formal
polynomials $I(A;x)$ and $I(H;x)$ of Equation (8) are equal, then $A$ and $H$
are isomorphic. Their vertex sets may differ. The comparison hypergraph $H$
is only required to be T2. [§4 question](https://arxiv.org/html/2303.01024v1#S4.p27.1) · [§5](https://arxiv.org/html/2303.01024v1#S5.p3.1) · [Preregistration #47787](https://github.com/the-omega-institute/trureturing/issues/47787#issuecomment-8148170916)

## Motivation

The independence polynomial records independent subsets by size. The
broader frozen refutation uses two T2-threshold hypergraphs with the same
size profile. Its five-vertex pair gives a concrete test of the narrower
question once an antiregular construction for one member is supplied.
[Broader problem and pair](zhang-2026-threshold-hypergraph-independence-polynomial.md)

## Gap

The missing bridge is the antiregular construction on the existing edge
set. Definition 1.1 starts at one vertex. A nonempty prefix of either string
in Equation (5) gives an edgeless hypergraph at every size below $k$.
In zero-based indices the first $k-1$ bits are zero. At index $k-1$ either
bit is allowed, and later bits alternate. Each $k$-subset can be added only
when its last vertex is introduced, and is added exactly when that bit is
one. `IsAntiregular` expresses this rule on every $k$-subset of
`Fin n` and transports it to the hypergraph through an introduction-order
equivalence.

The Lean `claim` keeps the source range $k \ge 3$ and both T2 premises.
Theorem 4.3 gives T2 for every $\{0,1\}$-constructable hypergraph, which
includes each antiregular construction. The Lean proof discharges both T2
premises with the concrete proofs for the witnesses. Each T2 assertion
permits its own real label function and threshold and tests every $k$-subset
using a strict inequality. The polynomial equality uses `Polynomial ℤ`, and
the conclusion uses an edge-preserving vertex equivalence. [Definition 1.1 and Equation (5)](https://arxiv.org/html/2303.01024v1#S1.Thmtheorem1) · [Equation (8)](https://arxiv.org/html/2303.01024v1#S1.p15.1) · [Definition 4.1(T2)](https://arxiv.org/html/2303.01024v1#S4.Thmtheorem1) · [Theorem 4.3](https://arxiv.org/html/2303.01024v1#S4.Thmtheorem3)

## Route

Take $k=3$, $A=K_5$ and $H=H_5$ on $0,1,2,3,4$. The string `00101`
in order $(3,1,2,0,4)$ contributes $123$ at its first one and
$014,024,034,124,134,234$ at its last one. These are exactly the seven
edges of $K_5$. The swap of $0$ and $3$ gives this order from the
increasing order. Each three-digit string denotes a triple.

| Hypergraph | Labels in vertex order $0,1,2,3,4$ | Threshold | Triples at or below threshold |
| --- | --- | --- | --- |
| $K_5$ | $(0,1,1,1,3)$ | $2$ | $012,013,023$ |
| $H_5$ | $(0,0,1,1,1)$ | $1$ | $012,013,014$ |

Each row's three triples are exactly the missing edges. All vertex subsets
of size below three are independent. The only independent triples are
the missing edges. Each four-set contains four distinct triples, so at
least one is an edge. Every larger set contains a four-set. The two
independence polynomials are therefore $1+5x+10x^2+3x^3$.

## Falsifier

The vertex degrees of $H_5$ in order are $(3,3,5,5,5)$, and those of $K_5$
are $(3,4,4,4,6)$. An edge-preserving vertex bijection sends the incident
edges of each vertex bijectively to the incident edges of its image.
Vertex $2$ of $H_5$ would require a vertex of degree five in $K_5$.
That contradicts the degree list and completes the mathematical counterexample.

On five vertices the string `00010` adds exactly three edges, all at the
fourth vertex. The string `00101` gives the last vertex degree six. $H_5$
has seven edges and no vertex of degree six, which rules out both
antiregular constructions.

## Evidence

Lean checks the closed `claim : Prop` and the theorem `result : Not claim`.
The private theorem `k5_antiregular` checks the edge rule on every subset of
`Fin 5` for the swap order and phase corresponding to `00101`. This
certificate is used when `result` specializes `claim` to $K_5,H_5$.
The proof applies the two frozen threshold certificates and the symmetric
polynomial equality, then transports edge membership along the inverse
vertex equivalence to contradict `not_isomorphic`.
[Companion Lean source](../D5/S3/Combinatorics/Hypergraphs/ZhangAntiregularIndependenceRefutation.lean)

The direct frozen dependency is `ZhangThresholdIndependenceRefutation`.
Its `Witnesses` namespace exports the existing constants `H5`, `K5`,
`h5_threshold`, `k5_threshold`, `polynomials_equal` and `not_isomorphic`.
The exports add no compiled declarations. The 34 included declaration
identities and module statement pin
`sha256:e4bf8be9117e77af98f94ae5acb663f6d21939b77b2f47351496a6a9276b36d4`
match the existing frozen state. The old `result` motivates the new question.
[Frozen owner state](../Golden/Frozen/state/D5/S3/Combinatorics/Hypergraphs/ZhangThresholdIndependenceRefutation.lean.json)

The new frozen record includes `IsAntiregular`, `claim`, `k5_antiregular`
and `result`. Its module statement pin is `sha256:b6b34275b3340a59e3f420d768dcd36a24ccda65148e9acd12551be9678f9a40`. The
settling declaration `D5/S3/Combinatorics/Hypergraphs/ZhangAntiregularIndependenceRefutation.result`
has statement ID `sha256:7bb3ccc7fc1551fd8ec9b64b8af09f0c3d8688a8dae6a544460f907949699a04`.
All four declarations have axiom closure `Classical.choice`, `Quot.sound`
and `propext`.
[New frozen state](../Golden/Frozen/state/D5/S3/Combinatorics/Hypergraphs/ZhangAntiregularIndependenceRefutation.lean.json)

The Scribe binds the dossier to `result` with a typed `Refuted` claim.
The admission basis is `open-problem-resolution` for the Tier 1 question in
[#47787](https://github.com/the-omega-institute/trureturing/issues/47787).
The proof shape is `content`, with `k5_antiregular` as the new certificate
and `certified-instance / refutes` as the utility. The designated `result`
is exempt from four-slot registration. This resolution has no digestion atom.
[Rendered Blueprint](../Blueprint/D5/S3/Combinatorics/Hypergraphs/ZhangAntiregularIndependenceRefutation.md)

## Triage

| Item | Evidence and scope |
| --- | --- |
| The exact uniqueness question within T2 | The displayed five-vertex counterexample supplies a negative mathematical answer. |
| Formal result | Lean proves `result : Not claim` using the five-vertex pair. |
| The scope of the obstruction | Independent-set counts lose incidence information. The three missing triples have a common pair in $H_5$ and a common single vertex in $K_5$. |
| Nearby statements | The source's formulas and Theorem 4.3 stand independently of uniqueness. A comparison restricted to two antiregular hypergraphs is outside this counterexample, as is a T1-threshold uniqueness question. |

## ASSUMED-UNVERIFIED

The source reading is limited to Zhang's arXiv v1. The preregistered
arXiv, Crossref and OpenAlex searches identified the preprint and its
journal version. Scoped repository searches identified the broader
refutation. These searches establish neither worldwide priority nor the
status of unpublished work. The final journal text remains unchecked.
[Source Library note](../Library/GraphInvariants/zhang2023thresholdindependence.md) · [Search scope](https://github.com/the-omega-institute/trureturing/issues/47787)
