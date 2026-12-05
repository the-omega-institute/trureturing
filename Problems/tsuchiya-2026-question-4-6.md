---
slug: tsuchiya-2026-question-4-6
bibkey: tsuchiya2026scott
doi: null
url: https://arxiv.org/abs/2610.35287v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Geometry/Ehrhart/TsuchiyaQuestion46.tsuchiya_question_4_6
---

# Tsuchiya Question 4.6

## Problem

Akiyoshi Tsuchiya asks the following in *Scott-type inequalities for trinomial
h*-polynomials*, Question 4.6, page 16. [Versioned source](https://arxiv.org/pdf/2610.35287v1#page=16)

> Does there exist an absolute constant $c>0$ such that
> $\operatorname{vol}(P)\leq c(b+1)$ for every lattice polytope $P$ with
> $h^*_P(t)=1+at^k+bt^{2k}$, $a\geq1$, $b\geq2$, $k\geq2$?

| Source clause | Lean counterpart |
| --- | --- |
| One positive absolute constant | The real numeral 14 in the bound conjunct, independent of all inputs |
| Every lattice polytope in each dimension | Implicit natural dimension and every `P : LatticePolytope d`, a finite integral convex hull spanning its affine-lattice coordinates |
| Exact Ehrhart numerator | Equality of the integer formal power series `hStar d (ehrhart P.carrier)` with the specified trinomial |
| Coefficients and exponent | Naturals `a b k` with `2 ≤ k ∨ a = 0`. The exact volume holds for every `b`. The bound takes `2 ≤ b ∨ a = 0`. The paper's `2 ≤ k` and `2 ≤ b` give the left branches, and its `1 ≤ a` restricts the inputs further. |
| Normalized volume | Lebesgue volume divided by the volume of the standard lattice simplex in the same dimension |

## Motivation

A single positive real $c=14$ works for all inputs in the paper's question.
The proof also computes the exact volume throughout the amended range. [Preregistration](https://github.com/the-omega-institute/trureturing/issues/40080)

## Gap

Theorem 1.2 gives a factor depending on $k$. Proposition 4.3 gives
$(8b^2)^b$. Proposition 4.2 gives linear estimates in two structural cases.

## Route

The hypothesis `2 ≤ k ∨ a = 0` makes the linear numerator coefficient
vanish. The polytope is therefore a simplex whose lattice points are its
vertices. Appending a leading one to each vertex gives a nonsingular integer
matrix. Its action on circle coordinates defines the finite simplex group.
Half-open representatives and nonnegative integer multiplicities decompose
integral cone points. Counts of height fibers then give the Ehrhart numerator
coefficients. The lattice index and change-of-variables formulas identify
the simplex group order and normalized volume with the same absolute determinant.

The identity is the only height-zero element. When $k=0$, the constant
coefficient forces $a=b=0$. The higher coefficients force the group to be a
singleton, so the volume is one. For $k>0$, the disjoint fibers at $0,k,2k$
have sizes $1,a,b$, giving volume $1+a+b$. When $b\ge2$, opposite heights
count the nonzero coordinates and the frozen finite-group theorem bounds
the order by $14(b+1)$. When $a=0$, the equality gives $b+1$ directly.
[Finite-group theorem](https://github.com/the-omega-institute/trureturing/pull/40090)

## Falsifier

An admissible numerator with normalized volume different from $1+a+b$
would contradict the equality. A normalized volume exceeding $14(b+1)$
when $b\ge2$ or $a=0$ would contradict the bound. The proof also depends on
the height-fiber computation, determinant normalization and dilate count.

## Evidence

`D5.S3.Combinatorics.Geometry.Ehrhart.SimplexHeightGroup.tsuchiya_question_4_6` gives the exact normalized volume
and the uniform bound. The declaration statement ID is
`sha256:c3f15d4af1144dce4e962bc87e1d9bbe264cc34132fc4ed876cc93d9b2a11e41` and the frozen module statement ID is
`sha256:1de0ed3553551be14ad8439c06d79bffa8a87f270e8ffb4c82011df988197094`.
[Lean source](../D5/S3/Combinatorics/Geometry/Ehrhart/TsuchiyaQuestion46.lean) ·
[Scribe theorem](../Blueprint/D5/S3/Combinatorics/Geometry/Ehrhart/TsuchiyaQuestion46.md) ·
[Freeze record](../Golden/Frozen/state/D5/S3/Combinatorics/Geometry/Ehrhart/TsuchiyaQuestion46.lean.json)

The six bridge modules also have freeze records. The finite-group bound
uses the previously frozen `TwoHeightCardinality` module.
[Height group](../Golden/Frozen/state/D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.lean.json) ·
[Cone](../Golden/Frozen/state/D5/S3/Combinatorics/Geometry/Ehrhart/SimplexCone.lean.json) ·
[Series](../Golden/Frozen/state/D5/S3/Combinatorics/Geometry/Ehrhart/SimplexEhrhartSeries.lean.json) ·
[Polytope](../Golden/Frozen/state/D5/S3/Combinatorics/Geometry/Ehrhart/LatticePolytopeEhrhart.lean.json) ·
[Simplex series](../Golden/Frozen/state/D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexEhrhart.lean.json) ·
[Simplex volume](../Golden/Frozen/state/D5/S3/Combinatorics/Geometry/Ehrhart/LatticeSimplexVolume.lean.json) ·
[Finite-group freeze record](../Golden/Frozen/state/D5/S3/Combinatorics/Geometry/Ehrhart/TwoHeightCardinality.lean.json)

The geometric comparisons use Tsuchiya's
Sections 1 and 2 and Batyrev–Hofscheier Remark 2.2 and Proposition 2.6.
[Simplex-group source](https://arxiv.org/pdf/1309.5312v1#page=7)

The endpoint has a `declared_validated` four-slot source-equivalence
registration with evidence reference `82715ec89945967a566ad1f0511e21394bffb93c022f9d10ac687ac76c38d7f5`
and an open continuation. [Endpoint Reg source](../Reg/D5/S3/Combinatorics/Geometry/Ehrhart/TsuchiyaQuestion46.lean)

**SimplexHeightGroup** has validated source-equivalence registrations for
`circle_rep`, `rep_cast`, `rep_mem` and `rep_unique`. Each has an open
continuation. [Bridge Reg source](../Reg/D5/S3/Combinatorics/Geometry/Ehrhart/SimplexHeightGroup.lean)

The following 19 bridge theorems have unfinished four-slot audits.
[#40108](https://github.com/the-omega-institute/trureturing/issues/40108)

- **SimplexHeightGroup** (8) — `card_group`, `finite_group`, `modOne_representative`, `modOne_zero_iff`, `realEquiv_apply`, `realMatrix_mulVec_cast`, `representative_integral`, `torusMap_modOne`.
- **SimplexCone** (5) — `cast_height`, `height_add_neg`, `height_zero`, `mulVec_zero`, `splitCone_height`.
- **SimplexEhrhartSeries** (1) — `hStar_cone_coeff`.
- **LatticePolytopeEhrhart** (1) — `simplex_of_hStar_one_zero`.
- **LatticeSimplexEhrhart** (3) — `hStar_simplex_coeff`, `liftVertices_zero`, `lift_det_ne_zero`.
- **LatticeSimplexVolume** (1) — `normalizedVolume_simplex`.

## Triage

Lean proves the paper's question with one absolute constant $c=14$,
chosen before all inputs. Tsuchiya's Example 4.5 gives volume $4(b+1)$
in the original range, so the optimal absolute constant lies between
four and fourteen.

For the Reeve tetrahedron with fourth vertex $(1,1,m)$ and other vertices
$0,e_1,e_2$, the group has order $m$. Its $m-1$ nonidentity elements all
have height two. This realizes $k=2$, $b=0$, $a=m-1$ and gives unbounded
volume at fixed $b=0$. With $m=2,3$ the same numerator also represents
the $k=1$, $a=0$, $b=1,2$ cases, with volumes two and three. At $b=1$
and positive $a$, Tsuchiya's ternary family realizes $k=3^s$, $a=9k-2$
and volume $9k$. At $k=9$ this gives $a=79$ and volume $81>28$.
For $s\ge2$ the exponents are nonsquarefree and the volumes unbounded.

The $2$ by $3$ rectangle has Ehrhart counts $(2j+1)(3j+1)$, numerator
$1+9t+2t^2$ and normalized volume $12$. Its positive linear coefficient
at $k=1$, $a=9$ falls outside the simplex argument. The general volume
identity for this range and Tsuchiya's Theorem 1.2 bound at $k=1$,
$a>0$, $b\ge2$ are literature results outside the Lean endpoint.
[Tsuchiya v1](https://arxiv.org/pdf/2610.35287v1)

## ASSUMED-UNVERIFIED

Literature completeness is `ASSUMED-UNVERIFIED`. The versioned preprint,
its author listing, and the repository lattice-polytope and issue searches
give the bounded comparison recorded in the preregistration. [#40080](https://github.com/the-omega-institute/trureturing/issues/40080)
