---
slug: smith-2026-sedenion-catalan-rigidity
bibkey: smith2026catalanaveraged
doi: 10.48550/arXiv.2611.38059
url: https://arxiv.org/abs/2611.38059v1
triage: theorem
motivation_gids:
  - D5/S3/Algebra/SmithSedenionRigidityRefutation.result
---

# Smith Open Problem 7.3 — sedenion Catalan rigidity

## Problem

Terence R. Smith, *Catalan-Averaged Products in the Octonions: Quaternionic Rigidity, Exact Bilinear Recurrence, and Non-Associative Exponential Decay*, arXiv:2611.38059v1 (26 November 2026), asks in Open Problem 7.3 whether the Universal Rigidity Theorem fails in the sixteen-dimensional sedenions. Theorem 4.2 (equation (19)) gives the octonion equivalence for every positive leaf count and every ordered tuple of nonzero elements. The proposed real sedenion extension is
$$
\forall N\ge1,\quad \forall x_1,\ldots,x_N\in\mathbb S\setminus\{0\},\qquad
\| \mathcal A_N(x_1,\ldots,x_N) \|=\prod_{i=1}^N\|x_i\|
\ \Longleftrightarrow\
\langle x_1,\ldots,x_N\rangle_{\mathbb R}\text{ is associative}.
$$

[Open Problem 7.3](https://arxiv.org/html/2611.38059v1#S7.Thmtheorem3) · [Theorem 4.2](https://arxiv.org/html/2611.38059v1#S4.Thmtheorem2) · [#41590](https://github.com/the-omega-institute/trureturing/issues/41590)

| Source clause | Lean counterpart |
| --- | --- |
| Every real sedenion | `Sedenion = (Fin 8 → ℝ) × (Fin 8 → ℝ)` |
| All positive leaf counts and ordered nonzero factors | `∀ (n : ℕ) (hn : 1 ≤ n) (xs : Fin n → Sedenion), (∀ i, xs i ≠ 0) → …` |
| Uniform Catalan average, equation (8) | `catalanAverage hn xs`, using `treesOfNumNodesEq (n - 1)` and `treeProduct` |
| Euclidean norm of the sixteen coordinates | `euclideanNorm` using `EuclideanSpace ℝ (Bool × Fin 8)` |
| Generated real unital subalgebra | `generated (Set.range xs)`, the intersection of real submodules containing the factors and unit and closed under the same product |
| Associativity on that subalgebra | `RealSubalgebra.Associative` |
| Rigidity equivalence and its refutation | `claim : Prop` and `result : ¬ claim` |

## Motivation

The octonion arguments rely on the multiplicative norm and alternativity. The sedenion extension is a test of the equality criterion when these structural properties fail.

## Gap

The equality criterion can fail already at two leaves, where the Catalan average contains only one product. The literature search documented in #41590 located no exact prior sedenion Catalan-rigidity settlement within the inspected scope.

## Route

Denote Smith's basis from equations (3)–(4) by $f_0,\dots,f_7$ and the D5 basis by $e_0,\dots,e_7$. The signed coordinate map sends
$(f_0,f_1,f_2,f_3,f_4,f_5,f_6,f_7)$ to
$(e_0,e_1,e_2,e_4,e_3,e_6,-e_7,e_5)$.
The coordinate map `toD5` sends each factor to D5 coordinates, and `fromD5`
maps the D5 product back to Smith's coordinates. The theorem `octMul_eq_smith`
verifies that the resulting product agrees coordinatewise with the bilinear
extension of Smith's signed table for every pair of real octonion vectors.

Use the fourth Cayley–Dickson doubling with the ordering of equation (6),

$$
(a,b)(c,d)=(ac-\bar d b,\ da+b\bar c).
$$

Take $X=(f_1,-f_2)$ and $B=(f_3,0)$. Both are nonzero. Direct multiplication gives

$$
XB=(f_7,f_5),\qquad XX=(-2f_0,0),\qquad
(XX)B=(-2f_3,0),\qquad X(XB)=(-2f_3,-2f_6).
$$

The squared norms of $X,B,XB$ are $2,1,2$. Since $C_1=1$, the
two-leaf average is $XB$ and its norm equals $\|X\|\|B\|$.
The generated subalgebra contains $X,B$, so associativity would force
$(XX)B=X(XB)$, contrary to the second block at coordinate 6.

## Falsifier

A different signed multiplication, a non-Euclidean norm, omission of the
nonzero-factor requirement, or a different definition of the generated
subalgebra changes the target. The coordinate transport, exact two-leaf
tree reduction, norm calculations and associator use one common real product.

## Evidence

The designated declaration is
`D5.S3.Algebra.SmithSedenionRigidityRefutation.result : ¬ claim`.
Its claim quantifies over the full real coordinate space and every positive leaf count.
The private helpers establish the exact basis transport, two-leaf reduction,
nonzeroness, norm equality and associator inequality. The D5 product is
`D5.S3.VertexAlgebra.MonsterTwistedOctonionNorm.mul`.
The admission basis is `open-problem-resolution (#41590; Refuted)`.

## Triage

The implication from norm equality to associativity of the generated subalgebra
is refuted, giving a negative answer to the proposed rigidity equivalence.
The questions about comparative growth and collapse rates and the effect of
nonuniform tree measures remain open in this unit.

## ASSUMED-UNVERIFIED

Worldwide priority and exhaustive literature coverage remain unverified.
