/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/GroupTheory/Perm/Partition
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/GroupTheory/Perm/Partition
   mirror-E: none(waiver:external-source-adaptation)
   anchors: []
   utility: none
   digest: Planar-map and permutation machinery for canonical graph layouts. -/

/- Adapted source: https://raw.githubusercontent.com/TauCetiProject/TauCeti/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/GroupTheory/Perm/Partition.lean.
License: docs/reports/licenses/TauCeti-LICENSE.txt; upstream copyright and attribution retained.
Changes: selected proof declarations and their source imports, aligned Lean and Mathlib APIs
with the pinned versions, split independent sections and changed D5 import paths.
Retire transplanted declarations when the actual pinned Mathlib supplies equivalent results
and replace their consumers by direct applications of that source. No independent
mathematical novelty or escape credit is claimed for the borrowed proof.
-/

/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Type
public import D5.S3.Combinatorics.Graph.OneBendUniversal.External.TauCeti.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.GroupTheory.Perm.Fin

/-!
# Cycle types that count fixed points

`Equiv.Perm.cycleType σ` lists the lengths of the cycles of `σ` that are at least two, so it
forgets the fixed points and is a partition of `σ.support.card` rather than of the ambient
cardinality. The factorization type of a polynomial modulo a prime is, by contrast, a partition
of the degree that keeps its parts equal to one. The corrected invariant

`σ.cycleType + Multiset.replicate (Fintype.card α - σ.support.card) 1`

is already in Mathlib: it is `(Equiv.Perm.partition σ).parts`, the multiset of parts of
`Equiv.Perm.partition`, and `Equiv.Perm.parts_partition` is its defining equation. This file adds
the API that a comparison with a multiset of factor degrees needs, on that multiset.

## Main results

* `fullCycleType` is the canonical name for the complete cycle-length multiset; its bridge to
  Mathlib's partition API and its sum, identity, conjugacy, and transport lemmas are included.
* `Equiv.Perm.count_one_parts_partition`, `Equiv.Perm.count_parts_partition_of_ne_one`: the parts
  equal to one are the fixed points of `σ`, and at every value other than one the multiset counts a
  part as often as `Equiv.Perm.cycleType` does. Together with Mathlib's
  `Equiv.Perm.filter_parts_partition_eq_cycleType` these say that no information is gained or
  lost.
* `Equiv.Perm.parts_partition_eq_cycleType_iff`: the correction is trivial exactly for a
  permutation with no fixed point.
* `Equiv.Perm.parts_partition_conj`: the multiset is constant on conjugacy classes.
* `Equiv.Perm.lcm_parts_partition`, `Equiv.Perm.sign_of_parts_partition`: the order and the sign
  of a permutation, read off the corrected multiset. These are the two invariants that a single
  exhibited factorization type contributes to the group that exhibits it.
* `Equiv.Perm.exists_orderOf_eq_iff`: the orders of the permutations of a finite type are exactly
  the least common multiples of the partitions of its cardinality.
* `Equiv.Perm.parts_partition_permCongr`: transport along an equivalence `α ≃ β` of the underlying
  types leaves it unchanged. Its ingredient `Equiv.Perm.cycleType_permCongr` is proved here too,
  since Mathlib records only `Equiv.Perm.sign_permCongr`. The form for `Equiv.permCongrHom`, the
  group isomorphism a relabelling induces, needs no separate lemma: Mathlib's `simp` lemma
  `Equiv.permCongrHom_coe` rewrites it to `Equiv.permCongr`.
* `Equiv.Perm.parts_partition_of_isCycle`, `Equiv.Perm.parts_partition_swap`: the values on a cycle
  and on a transposition, which are the two shapes the low-degree recognition theorems read.
* `Equiv.Perm.cycleType_eq_singleton_iff`: a single cycle length `n` characterizes a cycle moving
  `n` points; through `Equiv.Perm.filter_fullCycleType_eq_cycleType` this reads a cycle off a full
  cycle type.
* `Equiv.Perm.fullCycleType_eq_map_card_filter`: the full cycle type is the multiset of orbit
  sizes, read through any function whose fibres are the orbits.
* `Equiv.Perm.fullCycleType_eq_sum_subtypePerm`: the full cycle type is additive over the fibres
  of any function that `σ` preserves; `Equiv.Perm.fullCycleType_eq_add_subtypePerm` is the form
  for a `σ`-stable predicate and its complement.
* `Equiv.Perm.fullCycleType_eq_map_univ`: the full cycle type is the multiset of the cycle
  lengths, read through any finite type labelling the cycles.
* `Equiv.Perm.fullCycleType_of_forall_sameCycle`: a permutation with a single cycle through every
  point has full cycle type `{Fintype.card α}`.
* `Equiv.Perm.orbitQuotientEquivCycleFactorsSumFixedPoints`: the classes of `Equiv.Perm.SameCycle`
  are the nontrivial cycle factors together with the fixed points, via the point-level map
  `Equiv.Perm.cycleFactorOrFixedPoint`.
* `Equiv.Perm.fullCycleType_eq_map_card_orbit`: the full cycle type is the multiset of the sizes
  of the orbits of `⟨σ⟩` on the carrier, with `Equiv.Perm.sameCycle_iff_mem_orbit_zpowers`,
  `Equiv.Perm.coe_support_cycleOf_eq_orbit_zpowers` and `Equiv.Perm.orbit_zpowers_eq_singleton`
  identifying those orbits with the cycle supports and the fixed points.

## Implementation notes

The definition `fullCycleType σ` below uses the same `[Fintype α] [DecidableEq α]` arguments as
`Equiv.Perm.partition`, so the invariant is a wrapper around its defining expression. The
public `pos_of_mem_fullCycleType` lemma exposes the positivity of its parts
(`Nat.Partition.parts_pos`),
and `count_fullCycleType_of_ne_one` exposes the non-one count comparison. The filter lemma
(`Equiv.Perm.filter_parts_partition_eq_cycleType`) and the completeness of the conjugacy invariant
(`Equiv.Perm.partition_eq_of_isConj`) remain stated for `partition.parts` and are available through
the defining bridge. Downstream statements use `(Equiv.Perm.partition σ).parts`, which is a bare
`Multiset ℕ` and so can be compared with a multiset of factor degrees directly; it is the bundled
`σ.partition`, whose type `Nat.Partition n` is indexed by the ambient cardinality, that cannot.

Since `Equiv.Perm.partition` takes the `DecidableEq α` of its carrier as an instance argument and
is not `noncomputable`, the multiset below is written at the carrier's own instance rather than at
`Classical.propDecidable`, which is what the downstream comparison with a factorization type is
stated with. The invariant and its API are in the `Equiv.Perm` namespace, so permutation
expressions can use dot notation and the statements sit alongside the partition lemmas they
refine.
-/

public section

namespace Equiv.Perm

open Equiv Equiv.Perm

variable {α β : Type*}

section

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-! ### The two halves of the multiset -/

/-- The number of parts of `Equiv.Perm.partition` is the number of cycles of `σ` of length at
least two together with its fixed points. -/
@[simp]
theorem card_parts_partition (σ : Equiv.Perm α) :
    Multiset.card σ.partition.parts =
      Multiset.card σ.cycleType + (Fintype.card α - σ.support.card) := by
  rw [parts_partition, Multiset.card_add, Multiset.card_replicate]

/-! ### The correction term -/

/-! ### Special values -/

/-! ### Conjugacy -/

/-! ### Order and parity

The two invariants that a single exhibited factorization type contributes: the order of the
permutation it exhibits, which divides the order of any group containing it, and its sign. -/

end

section

variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-! ### Transport along an equivalence of the underlying types -/

/-! ### The canonical full cycle type API -/

/-! The filter and conjugacy forms of the partition API. -/

end

/-! ### Orbit sizes -/

section OrbitSizes

open MulAction

section

variable (σ : Equiv.Perm α)

end

variable [Fintype α] [DecidableEq α] (σ : Equiv.Perm α)

/-- The fixed points of a permutation are the complement of its support. -/
theorem card_subtype_apply_eq :
    Fintype.card {x : α // σ x = x} = Fintype.card α - σ.support.card := by
  have hp : (fun x : α => σ x = x) = (fun x => x ∈ σ.supportᶜ) := by
    funext x
    simp [mem_support]
  calc
    _ = Fintype.card {x : α // x ∈ σ.supportᶜ} := Fintype.card_congr (Equiv.subtypeEquivProp hp)
    _ = σ.supportᶜ.card := Fintype.card_coe _
    _ = Fintype.card α - σ.support.card := Finset.card_compl (s := σ.support)

/-- The cycle factor of a moved point, or the point itself when it is fixed: the point-level map
underlying `Equiv.Perm.orbitQuotientEquivCycleFactorsSumFixedPoints`. -/
def cycleFactorOrFixedPoint (x : α) :
    σ.cycleFactorsFinset ⊕ {x : α // σ x = x} :=
  if hx : σ x = x then Sum.inr ⟨x, hx⟩
  else Sum.inl ⟨σ.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hx)⟩

/-- At a fixed point `x`, `cycleFactorOrFixedPoint` returns `x` in the right summand. -/
@[simp]
theorem cycleFactorOrFixedPoint_of_apply_eq {x : α} (hx : σ x = x) :
    σ.cycleFactorOrFixedPoint x = Sum.inr ⟨x, hx⟩ :=
  dite_eq_left hx

/-- At a moved point `x`, `cycleFactorOrFixedPoint` returns `σ.cycleOf x` in the left summand. -/
@[simp]
theorem cycleFactorOrFixedPoint_of_apply_ne {x : α} (hx : σ x ≠ x) :
    σ.cycleFactorOrFixedPoint x =
      Sum.inl ⟨σ.cycleOf x, cycleOf_mem_cycleFactorsFinset_iff.mpr (mem_support.mpr hx)⟩ :=
  dite_eq_right hx

/-- The orbits of a permutation are its nontrivial cycle factors together with its fixed points.
This is the set-level decomposition underlying the full cycle partition: a nontrivial orbit is
sent to the unique member of `cycleFactorsFinset`, while a singleton orbit is sent to its fixed
point. -/
noncomputable def orbitQuotientEquivCycleFactorsSumFixedPoints :
    Quotient (SameCycle.setoid σ) ≃ σ.cycleFactorsFinset ⊕ {x : α // σ x = x} where
  toFun := Quotient.lift σ.cycleFactorOrFixedPoint fun x y hxy => by
    have hfixed : σ x = x ↔ σ y = y := SameCycle.apply_eq_self_iff hxy
    by_cases hx : σ x = x
    · rw [cycleFactorOrFixedPoint_of_apply_eq σ hx,
        cycleFactorOrFixedPoint_of_apply_eq σ (hfixed.mp hx)]
      exact congrArg Sum.inr (Subtype.ext (hxy.eq_of_left hx))
    · rw [cycleFactorOrFixedPoint_of_apply_ne σ hx,
        cycleFactorOrFixedPoint_of_apply_ne σ (mt hfixed.mpr hx)]
      exact congrArg Sum.inl (Subtype.ext hxy.cycleOf_eq)
  invFun := Sum.elim
    (fun c => Quotient.mk (SameCycle.setoid σ)
      (IsCycle.nonempty_support (mem_cycleFactorsFinset_iff.mp c.2).1).choose)
    (fun x => Quotient.mk (SameCycle.setoid σ) x.1)
  left_inv q := by
    induction q using Quotient.ind with
    | _ x =>
      by_cases hx : σ x = x
      · rw [Quotient.lift_mk, cycleFactorOrFixedPoint_of_apply_eq σ hx, Sum.elim_inr]
      · rw [Quotient.lift_mk, cycleFactorOrFixedPoint_of_apply_ne σ hx, Sum.elim_inl]
        exact Quotient.sound ((mem_support_cycleOf_iff' hx).mp (IsCycle.nonempty_support
          (mem_cycleFactorsFinset_iff.mp (cycleOf_mem_cycleFactorsFinset_iff.mpr
            (mem_support.mpr hx))).1).choose_spec).symm
  right_inv := by
    rintro (c | x)
    · have hc := (IsCycle.nonempty_support (mem_cycleFactorsFinset_iff.mp c.2).1).choose_spec
      rw [Sum.elim_inl, Quotient.lift_mk, cycleFactorOrFixedPoint_of_apply_ne σ
        (mem_support.mp (mem_cycleFactorsFinset_support_le c.2 hc))]
      exact congrArg Sum.inl (Subtype.ext (cycle_is_cycleOf hc c.2).symm)
    · rw [Sum.elim_inr, Quotient.lift_mk, cycleFactorOrFixedPoint_of_apply_eq σ x.2]

end OrbitSizes

end Equiv.Perm
