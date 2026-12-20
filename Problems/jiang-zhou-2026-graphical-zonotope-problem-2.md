---
slug: jiang-zhou-2026-graphical-zonotope-problem-2
bibkey: jiangzhou2026graphicalzonotope
doi: 10.48550/arXiv.2612.14165
url: https://arxiv.org/abs/2612.14165v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.result
---

# The number of integral decompositions in a graphical zonotope

## Problem

For a finite simple graph $G=(V,E)$, let $Z_G$ be the Minkowski sum of
$[e_u,e_v]$ over its edges $\{u,v\}$. For $k\geq1$ and
$x\in kZ_G\cap\mathbb Z^V$, Jiang and Zhou ask for the number of solutions
to $x=x_1+\cdots+x_k$ with $x_i\in Z_G\cap\mathbb Z^V$. The exact question
is “how can the number of solutions in this set of vector equations be
calculated?” Both the indexed-tuple and multiset readings are covered.
[arXiv:2612.14165v1, §4, pp. 21–22](https://arxiv.org/pdf/2612.14165v1#page=22) · [Preregistration #43975](https://github.com/the-omega-institute/trureturing/issues/43975)

## Motivation

Theorem 1.2 counts distinct lattice points of the whole dilate by its
spanning-forest Ehrhart polynomial and also gives the Ehrhart series.
The integer decomposition property in Theorem 1.3 ensures at least one
decomposition at each such point. Theorem 1.3 also asserts unimodality of
the h*-polynomial and two coefficient inequalities for bridgeless graphs.
The coefficient formulas below supply the multiplicity of the fiber over
a specified point.
[Theorems 1.2 and 1.3](https://arxiv.org/pdf/2612.14165v1#page=3)

## Gap

Several orientations can give the same incidence vector. The summands
of the equation range over distinct lattice points, so all orientations
with a given incidence vector contribute one available summand.

## Route

Form $Q_G(z)=\prod_{\{u,v\}\in E}(z_u+z_v)$ over the natural numbers and
put $A=\operatorname{supp}Q_G$. One can construct $A$ starting with
$\{0\}$ and replacing the current set at each edge by the union of its
shifts by $e_u$ and $e_v$. Each element of $A$ is the sum of one
endpoint vector per edge, hence lies in $Z_G$. Conversely, the real
segment weights of an integral zonotope point give one unit of mass per
edge. The mass on a vertex subset is bounded by the number of its
incident edges. Hall's theorem assigns all vertex demand slots to
distinct incident edges. The total number of slots equals the number
of edges, so this assignment uses every edge.

With $P_A(z)=\sum_{a\in A}z^a$, the ordered count is $[z^x]P_A(z)^k$.
Expanding the power picks one point at each of the $k$ positions.
The unordered count is
$[t^kz^x]\prod_{a\in A}\bigl(\sum_{j=0}^k t^jz^{ja}\bigr)$.
The exponent of $t$ is the sum of the chosen multiplicities and the
remaining exponents record their weighted vector sum. Truncation at
$k$ preserves that coefficient.

## Falsifier

A finite simple graph, a positive $k$, and a lattice point of $kZ_G$
for which either coefficient differs from the corresponding tuple or
multiset cardinality would refute the result.

## Evidence

The result theorem proves both equalities for the actual real
Minkowski sum and scalar dilate. The support theorem identifies
integral exponents in the sum, and the two counting proofs transport
the fibers to integer-valued tuples and multisets. The result is
uniform in the graph and includes isolated vertices, the empty edge
set, and the empty vertex type. [Lean theorem](../D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.lean) · [Scribe](../Blueprint/D5/S3/Combinatorics/Geometry/Ehrhart/JiangZhouProblemTwo.scribe.cs) · [Bibliography note](../Library/Convexity/jiangzhou2026graphicalzonotope.md)

## Triage

Tier 1 external named problem under the `open-problem-resolution`
admission basis. [Preregistration #43975](https://github.com/the-omega-institute/trureturing/issues/43975)

- **Proved.** The endpoint counts both ordered tuples and size-$k$
  multisets at every prescribed integral point of $kZ_G$. It includes
  $k=0$, where the sole point is zero and both counts are one. The
  coefficient identities are proved for arbitrary finite sets of
  nonnegative exponent vectors. The Hall bridge supplies that set for
  this graphical zonotope.
- **Calculated.** At $k=2$ and the degree vector $d=(\deg_G(v))_v$,
  reversing each edge choice sends $a$ to $d-a$. Each of the $|A|$ points
  gives exactly one ordered pair at $d$. Summing over all target exponents
  instead gives $|A|^2$. For $K_3$, $d=(2,2,2)$ and $A$ consists of the six
  permutations of $(2,1,0)$ and the center $(1,1,1)$. Three complementary
  pairs and the repeated center give $2\cdot3+1=7$ ordered tuples and
  $3+1=4$ multisets. The raw edge product weights the center by two and
  would give $6+2^2=10$ at this exponent when squared.
- **Unresolved here.** The result addresses Problem 2. Section 4's other
  questions concern a graph-statistic formula for the h*-polynomial
  (Problem 1), an identity relating that polynomial to the Tutte or
  arithmetic Tutte polynomial (Problem 3), log-concavity and
  $\gamma$-positivity (Problem 4), and root bounds or exact roots for
  graph families (Problem 5). Their status is outside this result.
  [Jiang–Zhou, §4](https://arxiv.org/pdf/2612.14165v1#page=21)

## ASSUMED-UNVERIFIED

Hakimi and Postnikov give feasibility criteria. Backman–Baker–Yuen
Proposition 4.1.3 gives the summand set up to the integral translation
from signed incidence segments to endpoint segments. Stanley's formula
(Theorem 5.1.2 in Backman–Baker–Yuen) and the quotient-lattice formula in *Exact lattice counts for a compact
convex set plus integral segments*, Theorem 1, count distinct lattice
points over the whole set. The recorded screen found no dedicated formula
for the multiplicity at a prescribed point. It covers the preprint,
related literature, and arXiv, DataCite, Zenodo, OpenAlex and Semantic
Scholar. The separate OpenAlex citing-works query was rate-limited.
Later citation coverage is incomplete and priority beyond the screen
remains unverified. [Bibliography note](../Library/Convexity/jiangzhou2026graphicalzonotope.md) · [Issue #43975](https://github.com/the-omega-institute/trureturing/issues/43975)
