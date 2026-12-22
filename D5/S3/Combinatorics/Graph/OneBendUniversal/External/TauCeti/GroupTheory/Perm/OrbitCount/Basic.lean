/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/GroupTheory/Perm/OrbitCount/Basic
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/GroupTheory/Perm/OrbitCount/Basic
   mirror-E: none(waiver:external-source-adaptation)
   anchors: []
   utility: none
   digest: Planar-map and permutation machinery for canonical graph layouts. -/

/- Adapted source: https://raw.githubusercontent.com/TauCetiProject/TauCeti/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/GroupTheory/Perm/OrbitCount/Basic.lean.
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

public import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Logic.Equiv.Option
import D5.S3.Combinatorics.Graph.OneBendUniversal.External.TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import D5.S3.Combinatorics.Graph.OneBendUniversal.External.TauCeti.GroupTheory.Perm.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.Perm.Cycle.PossibleTypes
import Mathlib.GroupTheory.Perm.Fin

/-!
# The number of orbits of a permutation

A permutation `σ` of a type `α` partitions `α` into the classes of `Equiv.Perm.SameCycle σ`.
This file counts them: `TauCeti.orbitCount σ` is the cardinality of that quotient. Unlike
`Equiv.Perm.cycleType`, which records only the cycles of length at least two, every fixed point
of `σ` contributes an orbit of its own here.

The file then proves how the count responds to three ways of changing a permutation: adjoining a
point, splicing a fixed point into another orbit, and merging two orbits. The first two compare a
permutation with one of a *different* type and are stated to allow that; the third compares two
permutations of the same type.

* `TauCeti.orbitCount_conj`: conjugation does not change the number of orbits.
* `TauCeti.orbitCount_mul_comm` and `Equiv.Perm.sameCycle_mul_comm_iff`: the two products `σ * τ`
  and `τ * σ` are conjugate, so they have the same number of orbits, and their cycles correspond
  under `σ`.
* `TauCeti.orbitCount_prodCongrRight_const`: permuting the second factor of a product by the same
  permutation over every point of the first multiplies the number of orbits by the size of the
  first factor.
* `Equiv.Perm.orbitCount_eq_card_parts_partition`: on a finite type, the orbit count is the number
  of parts in Mathlib's full, fixed-point-aware permutation partition, through the decomposition
  `Equiv.Perm.orbitQuotientEquivCycleFactorsSumFixedPoints` of `TauCeti.GroupTheory.Perm.Partition`.
* `TauCeti.orbitCount_eq_one_of_forall_sameCycle`: a transitive permutation of a nonempty type has
  orbit count one.
* `TauCeti.exists_not_sameCycle_apply_of_isPretransitive_closure`: if `σ` has more than one
  orbit but generates a transitive group together with a set `S`, then some member of `S`
  moves a point to another orbit of `σ`.
* `Equiv.Perm.orbitCount_le_card`: on a finite type, a permutation has at most as many orbits as
  the type has points, the orbits being the classes of a partition of it.
* `Equiv.Perm.SameCycle.of_forall_sameCycle_apply`: a permutation moving every point within its
  cycle of `π` has each of its cycles inside a cycle of `π`.
* `TauCeti.orbitCount_le_card_orbitRelQuotient`: a subgroup of permutations moving every point
  within its cycle of `π` has at least as many orbits as `π`.
* `Equiv.Perm.card_le_orderOf_mul_orbitCount`: conversely, the number of points is at most the
  order of the permutation times its number of orbits, each orbit length dividing the order.
* `Equiv.Perm.sign_eq_neg_one_pow_card_sub_orbitCount`: the sign is determined by the parity of
  the number of points minus the number of orbits.
* `TauCeti.orbitCount_add_one_eq_of_semiconj`: if `σ : Equiv.Perm α` is carried by an injection
  `f : α → β` to `τ : Equiv.Perm β`, and `f` misses exactly one point `p` of `β`, then `τ` has one
  orbit more than `σ` — the extra orbit is the fixed point `p`.
* `TauCeti.orbitCount_mul_swap_add_one`: multiplying a permutation by a transposition that moves
  one of its fixed points splices that fixed point into another orbit, so the count drops by one.
* `List.IsSwapForest.map` transports swap forests along embeddings.
* `List.IsSwapForest.orbitCount_mul_add_length`: a swap forest of `n` transpositions removes
  `n` orbits from a permutation fixing its inserted endpoints; `orbitCount_add_length`
  specializes this to the identity.
* `TauCeti.orbitCount_add_one_of_merge`: if the orbits of `τ` are the orbits of `σ` with the orbit
  of one point and the orbit of another merged, then `τ` has one orbit fewer.

Composing `TauCeti.orbitCount_add_one_eq_of_semiconj` with `TauCeti.orbitCount_mul_swap_add_one`
says that adjoining a point to a permutation and immediately splicing it into an existing orbit
leaves the number of orbits unchanged. That composite is the reason this file exists: it is the
invariance of the number of components of a link under the stabilization move on braids, in
`TauCeti/KnotTheory/Markov/Basic.lean`.

## Implementation notes

`orbitCount` is `Nat.card` of a `Quotient`, so it is `0` when the permutation has infinitely many
orbits or no orbits at all. The three orbit-addition and orbit-removal results assume only that the
quotient of the relevant permutation by `Equiv.Perm.SameCycle` is finite; conjugation preserves
the count without any finiteness assumption.

The two cross-type results, `TauCeti.orbitCount_add_one_eq_of_semiconj` and
`TauCeti.orbitCount_mul_swap_add_one`, are deduced from one private lemma,
`orbitCount_add_one_eq_aux`, whose input is a map `F : α → β` carrying the orbits of `σ`
bijectively onto the orbits of `τ` other than a fixed point `p` of `τ`. Its `SameCycle` hypothesis
comes from Mathlib's `Equiv.Perm.sameCycle_extendDomain` for adjoining a point. For splicing a
point into an orbit, a one-step statement is propagated over all integer powers by the private
lemma `sameCycle_zpow_of_forall_sameCycle_apply`, whose public form is
`Equiv.Perm.SameCycle.map_of_forall_sameCycle_apply`. `TauCeti.orbitCount_add_one_of_merge` does not
go through that lemma: it exhibits the orbits of `τ` as the orbits of `σ` with one class removed
and finishes through `Equiv.optionSubtypeNe`.
-/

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
end


public section

namespace TauCeti

open Equiv Equiv.Perm

variable {α β : Type*}

/-- The number of orbits of the cyclic group generated by a permutation `σ`, that is, the number
of classes of `Equiv.Perm.SameCycle σ`. Every fixed point of `σ` is an orbit, so on a finite type
this counts the cycles of `σ` *together with* its fixed points, whereas
`Equiv.Perm.cycleType` records only the former. Being a `Nat.card`, it is `0` when there are
infinitely many orbits. -/
noncomputable def orbitCount (σ : Equiv.Perm α) : ℕ :=
  Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ))

/-- The orbit count is the cardinality of the type of orbits. -/
theorem orbitCount_def (σ : Equiv.Perm α) :
    orbitCount σ = Nat.card (Quotient (Equiv.Perm.SameCycle.setoid σ)) := (rfl)

/-- Each point of `α` is its own orbit under the identity permutation. -/
@[simp]
theorem orbitCount_one : orbitCount (1 : Equiv.Perm α) = Nat.card α := by
  refine (Nat.card_congr (Equiv.ofBijective (Quotient.mk (SameCycle.setoid (1 : Perm α)))
    ⟨fun x y hxy ↦ ?_, Quotient.mk_surjective⟩)).symm
  exact sameCycle_one.mp (Quotient.eq.mp hxy)

/-- A permutation of a finite type has at most as many orbits as there are points. -/
theorem _root_.Equiv.Perm.orbitCount_le_card [Finite α] (σ : Equiv.Perm α) :
    orbitCount σ ≤ Nat.card α :=
  Nat.card_le_card_of_surjective (Quotient.mk (SameCycle.setoid σ)) Quotient.mk_surjective

/-- Conjugate permutations have the same number of orbits: conjugation by `g` relabels the points
by `g`, hence relabels the orbits. -/
@[simp]
theorem orbitCount_conj (g σ : Equiv.Perm α) : orbitCount (g * σ * g⁻¹) = orbitCount σ := by
  refine (Nat.card_congr (Quotient.congr (ra := SameCycle.setoid σ)
    (rb := SameCycle.setoid (g * σ * g⁻¹)) g fun x y ↦ ?_)).symm
  have h : SameCycle (g * σ * g⁻¹) (g x) (g y) ↔ SameCycle σ x y := by
    rw [sameCycle_conj]
    simp
  exact h.symm

/-- The two products of a pair of permutations have the same number of orbits, being conjugate
by either factor. -/
theorem orbitCount_mul_comm (σ τ : Equiv.Perm α) : orbitCount (σ * τ) = orbitCount (τ * σ) := by
  rw [← orbitCount_conj σ (τ * σ)]
  group

/-- Transporting a permutation along an equivalence of its underlying type does not change its
number of orbits. -/
@[simp]
theorem _root_.Equiv.orbitCount_permCongr (e : α ≃ β) (σ : Equiv.Perm α) :
    orbitCount (e.permCongr σ) = orbitCount σ := by
  refine (Nat.card_congr (Quotient.congr (ra := SameCycle.setoid σ)
    (rb := SameCycle.setoid (e.permCongr σ)) e fun x y ↦ ?_)).symm
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨i, ?_⟩
    have hz : e.permCongr (σ ^ i) = (e.permCongr σ) ^ i := by
      simpa only [Equiv.permCongrHom_coe] using map_zpow e.permCongrHom σ i
    rw [← hz, Equiv.permCongr_apply, Equiv.symm_apply_apply, hi]
  · rintro ⟨i, hi⟩
    refine ⟨i, e.injective ?_⟩
    have hz : e.permCongr (σ ^ i) = (e.permCongr σ) ^ i := by
      simpa only [Equiv.permCongrHom_coe] using map_zpow e.permCongrHom σ i
    rw [← hz, Equiv.permCongr_apply, Equiv.symm_apply_apply] at hi
    exact hi

section Finite

variable [Fintype α] [DecidableEq α]

/-- The number of permutation orbits is the number of parts in its full cycle partition. This
identifies `orbitCount`, defined from `SameCycle`, with Mathlib's fixed-point-aware cycle data. -/
theorem _root_.Equiv.Perm.orbitCount_eq_card_parts_partition (σ : Equiv.Perm α) :
    orbitCount σ = σ.partition.parts.card := by
  classical
  rw [orbitCount, Nat.card_eq_fintype_card,
    Fintype.card_congr σ.orbitQuotientEquivCycleFactorsSumFixedPoints, Fintype.card_sum,
    Fintype.card_coe]
  rw [Equiv.Perm.card_subtype_apply_eq, Equiv.Perm.card_parts_partition, Equiv.Perm.cycleType_def]
  simp

end Finite

/-- Propagate a one-step comparison over all integer powers: if every point `x` of `β` lies in the
same `π`-cycle as its image `g x` does after one step of `σ`, then it lies in the same `π`-cycle
as its image after any number of steps, forwards or backwards. -/
private theorem sameCycle_zpow_of_forall_sameCycle_apply {π : Equiv.Perm α}
    {σ : Equiv.Perm β} {g : β → α}
    (h : ∀ x, SameCycle π (g x) (g (σ x))) (i : ℤ) (x : β) :
    SameCycle π (g x) (g ((σ ^ i) x)) := by
  have hinv : ∀ x, SameCycle π (g x) (g (σ⁻¹ x)) := fun x ↦ by
    have hx : σ (σ⁻¹ x) = x := by simp
    have hstep := h (σ⁻¹ x)
    rw [hx] at hstep
    exact hstep.symm
  have hneg : (σ : Equiv.Perm β) ^ (-1 : ℤ) = σ⁻¹ := by simp
  induction i using Int.induction_on generalizing x with
  | zero => simpa using SameCycle.refl π (g x)
  | succ k ih =>
    rw [zpow_add, zpow_one, Equiv.Perm.mul_apply]
    exact (h x).trans (ih (σ x))
  | pred k ih =>
    rw [sub_eq_add_neg, zpow_add, hneg, Equiv.Perm.mul_apply]
    exact (hinv x).trans (ih (σ⁻¹ x))

/-- If a map `g` carries every point and its image under `σ` into one cycle of `π`, then it carries
each cycle of `σ` into a cycle of `π`. -/
theorem _root_.Equiv.Perm.SameCycle.map_of_forall_sameCycle_apply {π : Equiv.Perm α}
    {σ : Equiv.Perm β} {g : β → α} (h : ∀ x, π.SameCycle (g x) (g (σ x))) {x y : β}
    (hxy : σ.SameCycle x y) : π.SameCycle (g x) (g y) := by
  obtain ⟨i, rfl⟩ := hxy
  exact sameCycle_zpow_of_forall_sameCycle_apply h i x

/-- If `τ` moves every point within its cycle of `π`, then each cycle of `τ` lies in a cycle of
`π`. -/
theorem _root_.Equiv.Perm.SameCycle.of_forall_sameCycle_apply {π τ : Equiv.Perm α}
    (h : ∀ x, π.SameCycle x (τ x)) {x y : α} (hxy : τ.SameCycle x y) : π.SameCycle x y :=
  hxy.map_of_forall_sameCycle_apply (g := id) h

/-- If every permutation in a subgroup `H` moves every point within its cycle of `π`, then `H` has
at least as many orbits as `π`: each orbit of `H` lies in a cycle of `π`. -/
theorem orbitCount_le_card_orbitRelQuotient [Finite α] {π : Equiv.Perm α}
    {H : Subgroup (Equiv.Perm α)} (hH : ∀ g ∈ H, ∀ x, π.SameCycle x (g x)) :
    orbitCount π ≤ Nat.card (MulAction.orbitRel.Quotient H α) := by
  let f : MulAction.orbitRel.Quotient H α → Quotient (SameCycle.setoid π) :=
    fun q => Quotient.liftOn' q (fun x => Quotient.mk'' x) fun a b hab => by
      apply Quotient.sound
      rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff] at hab
      obtain ⟨g, rfl⟩ := hab
      exact (hH g g.2 b).symm
  have hf : Function.Surjective f := by
    intro q
    induction q using Quotient.inductionOn'
    exact ⟨Quotient.mk'' _, rfl⟩
  rw [orbitCount_def]
  exact Nat.card_le_card_of_surjective f hf

/-- **Merging two orbits removes one orbit.** If every orbit of `σ` is contained in an orbit of
`τ`, if two points `a` and `b` lying in different orbits of `σ` lie in one orbit of `τ`, and if no
orbit of `τ` merges more than those two, then `τ` has exactly one orbit fewer than `σ`. The last
hypothesis is the honest content: without it nothing stops `τ` from gluing the orbits of `σ`
wholesale. -/
theorem orbitCount_add_one_of_merge {σ τ : Equiv.Perm α}
    [Finite (Quotient (SameCycle.setoid σ))] {a b : α}
    (hle : ∀ {u v : α}, SameCycle σ u v → SameCycle τ u v)
    (hmerge : ∀ {u v : α}, SameCycle τ u v → SameCycle σ u v ∨
      ((SameCycle σ u a ∨ SameCycle σ u b) ∧ (SameCycle σ v a ∨ SameCycle σ v b)))
    (hab : SameCycle τ a b) (hnab : ¬ SameCycle σ a b) :
    orbitCount τ + 1 = orbitCount σ := by
  classical
  -- The orbits of `τ` are the orbits of `σ` other than the orbit of `b`, which has been absorbed
  -- into the orbit of `a`.
  have key : {c : Quotient (SameCycle.setoid σ) // c ≠ Quotient.mk _ b} ≃
      Quotient (SameCycle.setoid τ) := by
    refine Equiv.ofBijective (fun c ↦ Quotient.map id (fun _ _ h ↦ hle h) c.val) ⟨?_, ?_⟩
    · rintro ⟨c, hc⟩ ⟨d, hd⟩ hcd
      obtain ⟨u, rfl⟩ := Quotient.exists_rep c
      obtain ⟨v, rfl⟩ := Quotient.exists_rep d
      have hub : ¬ SameCycle σ u b := fun h ↦ hc (Quotient.sound h)
      have hvb : ¬ SameCycle σ v b := fun h ↦ hd (Quotient.sound h)
      refine Subtype.ext (Quotient.sound ?_)
      rcases hmerge (Quotient.exact hcd) with huv | ⟨hu, hv⟩
      · exact huv
      · exact (hu.resolve_right hub).trans (hv.resolve_right hvb).symm
    · intro c
      obtain ⟨z, rfl⟩ := Quotient.exists_rep c
      by_cases hzb : SameCycle σ z b
      · exact ⟨⟨Quotient.mk _ a, fun h ↦ hnab (Quotient.exact h)⟩,
          Quotient.sound (hab.trans (hle hzb).symm)⟩
      · exact ⟨⟨Quotient.mk _ z, fun h ↦ hzb (Quotient.exact h)⟩, rfl⟩
  unfold orbitCount
  rw [← Nat.card_congr key, ← Finite.card_option]
  exact Nat.card_congr (Equiv.optionSubtypeNe (Quotient.mk (SameCycle.setoid σ) b))

end TauCeti
