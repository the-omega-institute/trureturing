/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/RibbonGraph/Contraction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/External/PaperLib/Combinatorics/RibbonGraph/Contraction
   mirror-E: none(waiver:external-source-adaptation)
   anchors: []
   utility: none
   digest: Planar-map and permutation machinery for canonical graph layouts. -/

/- Adapted source: https://raw.githubusercontent.com/google-deepmind/formal-papers/73c76b4ba5589d4214cc55baeacc7d3984d29c86/PaperLib/Combinatorics/RibbonGraph/Contraction.lean.
License: docs/reports/licenses/OneBendPaperLib-LICENSE.txt; upstream copyright and attribution retained.
Changes: selected proof declarations and their source imports, aligned Lean and Mathlib APIs
with the pinned versions, split independent sections and changed D5 import paths.
Retire transplanted declarations when the actual pinned Mathlib supplies equivalent results
and replace their consumers by direct applications of that source. No independent
mathematical novelty or escape credit is claimed for the borrowed proof.
-/

module

public import D5.S3.Combinatorics.Graph.OneBendUniversal.External.TauCeti.Combinatorics.Enumerative.PerfectMatching
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.Setoid.Partition
public import Mathlib.Order.Partition.Finpartition
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Equitabilise
public import Mathlib.Data.Set.Finite.Range
public import Mathlib.Data.Finset.Max
public import D5.S3.Combinatorics.Graph.OneBendUniversal.External.TauCeti.GroupTheory.Perm.OrbitCount.Basic
public import Mathlib.GroupTheory.Perm.Fin
public import D5.S3.Combinatorics.Graph.OneBendUniversal.External.TauCeti.GroupTheory.Perm.SwapFactors
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Group.End
public import Mathlib.Algebra.NeZero
public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Order.SuccPred.IntervalSucc
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring
public import D5.S3.Combinatorics.Graph.OneBendUniversal.External.TauCeti.GroupTheory.GroupAction.Closure

import D5.S3.Combinatorics.Graph.OneBendUniversal.External.TauCeti.Algebra.GroupAction.OrbitRelQuotient

/-!
# Edge Deletion–Contraction Calculus and Canonical Chord-Diagram Planarity

This module extends `TauCeti.Combinatorics.RibbonGraph.Contraction` and
`TauCeti.Combinatorics.ChordDiagram` with the algebraic deletion–contraction calculus on finite dart
sets and the canonical chord-diagram planarity theory for spanning-tree contractions:

* **Active edge count and dart Euler characteristic**: on `[Fintype X]`, `involutionEdgeCount α =
  Fintype.card X - orbitCount α` counts active edges (`2 * involutionEdgeCount α =
  Fintype.card {x // α x ≠ x}` for involutions), and `dartEulerChar ρ α = orbitCount ρ -
  involutionEdgeCount α + orbitCount (α * ρ)` gives `V - E + F`, which is universally even and at
  most twice the number of `<ρ, α>`-orbits (`≤ 2` under pretransitivity on nonempty `X`).
* **Single-edge contraction, deletion, and Poincaré duality**: `contractRot` and `deleteInvolution`
  preserve boundary faces under contraction
  (`deleteInvolution α x * contractRot ρ α x = α * ρ`), satisfy the four exact Euler characteristic
  step laws, and intertwine contraction with deletion under vertex–face Poincaré duality.
* **Spanning-tree contractions and canonical chord-diagram planarity**: every
  `c : SpanningTreeContraction ρ α` forces `Nonempty X`, conserves `dartEulerChar`, satisfies the
  first-Betti band-count identity `involutionEdgeCount c.matching + orbitCount ρ =
  involutionEdgeCount α + 1`, and characterizes ribbon trees by `c.matching = 1 ↔
  involutionEdgeCount α + 1 = orbitCount ρ`. Via `c.cyclicNumbering`, `c.chordMatching` defines
  `c.IsPlanarContraction`, equivalent to `dartEulerChar ρ α = 2` and hence independent of both the
  cyclic numbering and the spanning tree, separated by nested and crossing witnesses on `Fin 4`.

## Main declarations

* `TauCeti.involutionEdgeCount`, `TauCeti.two_mul_involutionEdgeCount`, `TauCeti.dartEulerChar`,
  `TauCeti.even_dartEulerChar`, `TauCeti.dartEulerChar_le_two_mul_orbits`,
  `TauCeti.dartEulerChar_le_two_of_isPretransitive`.
* `TauCeti.contractRot`, `TauCeti.deleteInvolution`,
  `TauCeti.dartEulerChar_contract_of_not_sameCycle`, `TauCeti.dartEulerChar_contract_of_sameCycle`,
  `TauCeti.dartEulerChar_delete_of_not_sameCycle_face`,
  `TauCeti.dartEulerChar_delete_of_sameCycle_face`, `TauCeti.contractRot_face_eq_delete_face`,
  `TauCeti.deleteInvolution_mul_contractRot_face`.
* `TauCeti.SpanningTreeContraction.dartEulerChar_eq`,
  `TauCeti.SpanningTreeContraction.involutionEdgeCount_matching_add`,
  `TauCeti.SpanningTreeContraction.matching_eq_one_iff`,
  `TauCeti.SpanningTreeContraction.cyclicNumbering`,
  `TauCeti.SpanningTreeContraction.chordMatching`,
  `TauCeti.SpanningTreeContraction.IsPlanarContraction`,
  `TauCeti.SpanningTreeContraction.isPlanarContraction_iff_dartEulerChar_eq_two`,
  `TauCeti.SpanningTreeContraction.isNoncrossingMatching_permCongr_iff_isPlanarContraction`,
  `TauCeti.SpanningTreeContraction.isPlanarContraction_iff_isPlanarContraction`.
* `TauCeti.planarFin4Contraction`, `TauCeti.crossingFin4Contraction`,
  `TauCeti.exists_nontrivial_isPlanarContraction_and_not`.
-/

public section

open Equiv Equiv.Perm MulAction

namespace TauCeti

/-! ### 1. Active Edge Count and Dart Euler Characteristic -/

section DartEulerCharacteristic

variable {X Y : Type*}

/-- The **active edge count** of a permutation `α` on a finite set `X` of darts, defined as
`Fintype.card X - orbitCount α`. When `α` is an involution, fixed points cancel and each `2`-element
orbit `{x, α x}` contributes one active edge; in general this equals the reflection length of
`α`. -/
noncomputable def involutionEdgeCount [Fintype X] (α : Perm X) : ℕ :=
  Fintype.card X - orbitCount α

/-- Defining formula for `TauCeti.involutionEdgeCount`. -/
theorem involutionEdgeCount_def [Fintype X] (α : Perm X) :
    involutionEdgeCount α = Fintype.card X - orbitCount α := (rfl)

/-- Because every permutation has at most `Fintype.card X` orbits, the active edge count and the
orbit count sum to `Fintype.card X` without subtraction truncation. -/
theorem involutionEdgeCount_add_orbitCount [Fintype X] (α : Perm X) :
    involutionEdgeCount α + orbitCount α = Fintype.card X := by
  have hle : orbitCount α ≤ Fintype.card X := by
    simpa only [Nat.card_eq_fintype_card] using α.orbitCount_le_card
  rw [involutionEdgeCount_def]
  exact Nat.sub_add_cancel hle

/-- Transporting a permutation along an equivalence of finite types preserves its active edge
count. -/
theorem involutionEdgeCount_permCongr [Fintype X] [Fintype Y] (e : X ≃ Y) (α : Perm X) :
    involutionEdgeCount (e.permCongr α) = involutionEdgeCount α := by
  rw [involutionEdgeCount_def, involutionEdgeCount_def, Fintype.card_congr e.symm,
    Equiv.orbitCount_permCongr]

/-- The **dart Euler characteristic** `V - E + F` of a pair of permutations `(ρ, α)` on a finite
type `X`, defined as `(orbitCount ρ : ℤ) - involutionEdgeCount α + orbitCount (α * ρ)`. -/
noncomputable def dartEulerChar [Fintype X] (ρ α : Perm X) : ℤ :=
  (orbitCount ρ : ℤ) - involutionEdgeCount α + orbitCount (α * ρ)

/-- Defining formula for `TauCeti.dartEulerChar`. -/
theorem dartEulerChar_def [Fintype X] (ρ α : Perm X) :
    dartEulerChar ρ α = (orbitCount ρ : ℤ) - involutionEdgeCount α + orbitCount (α * ρ) := (rfl)

/-- Symmetric three-orbit-count formula: `dartEulerChar ρ α` equals the sum of the orbit counts of
`ρ`, `α`, and `α * ρ` minus `Fintype.card X`. -/
theorem dartEulerChar_eq_sum_sub_card [Fintype X] (ρ α : Perm X) :
    dartEulerChar ρ α =
      (orbitCount ρ : ℤ) + orbitCount α + orbitCount (α * ρ) - Fintype.card X := by
  have h := involutionEdgeCount_add_orbitCount α
  rw [dartEulerChar_def]
  omega

/-- Transporting both permutations along an equivalence of finite types preserves
`dartEulerChar`. -/
theorem dartEulerChar_permCongr [Fintype X] [Fintype Y] (e : X ≃ Y) (ρ α : Perm X) :
    dartEulerChar (e.permCongr ρ) (e.permCongr α) = dartEulerChar ρ α := by
  rw [dartEulerChar_def, dartEulerChar_def, involutionEdgeCount_permCongr,
    ← Equiv.permCongr_mul, Equiv.orbitCount_permCongr, Equiv.orbitCount_permCongr]

/-- **Universal component bound.** For arbitrary permutations `ρ` and `α` on a finite type `X`,
`dartEulerChar ρ α` is at most twice the number of `<ρ, α>`-orbits. -/
theorem dartEulerChar_le_two_mul_orbits [Fintype X] (ρ α : Perm X) :
    dartEulerChar ρ α ≤
      2 * (Nat.card (orbitRel.Quotient (Subgroup.closure {ρ, α}) X) : ℤ) := by
  have hbound := ρ.orbitCount_add_orbitCount_add_orbitCount_mul_le α
  rw [Nat.card_eq_fintype_card] at hbound
  rw [dartEulerChar_eq_sum_sub_card]
  omega

end DartEulerCharacteristic

/-! ### 2. Single-Edge Contraction, Single-Edge Deletion, and Deletion–Contraction Duality -/

section EdgeDeletionContraction

variable {X : Type*} [DecidableEq X]

section FintypeStepLaws

variable [Fintype X]

end FintypeStepLaws

end EdgeDeletionContraction

/-! ### 3. Spanning-Tree Contraction Conservation Laws and Canonical Chord Planarity -/

namespace SpanningTreeContraction

section General

variable {X : Type*} {ρ α : Perm X}

end General

section Fintype

variable {X : Type*} [Fintype X] {ρ α : Perm X}

end Fintype

end SpanningTreeContraction

/-! ### 4. Concrete Planar and Non-Planar Contraction Witnesses on Four Darts -/

section Fin4Witnesses

end Fin4Witnesses

end TauCeti
