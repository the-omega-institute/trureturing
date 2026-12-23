/- GID: D5/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/GroupTheory/Perm/Basic
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/OneBendUniversal/External/TauCeti/GroupTheory/Perm/Basic
   mirror-E: none(waiver:external-source-adaptation)
   anchors: []
   utility: none
   digest: Planar-map and permutation machinery for canonical graph layouts. -/

/- Adapted source: https://raw.githubusercontent.com/TauCetiProject/TauCeti/d91980bdc255e6e50506be147ad9bcb88eb9fcc0/TauCeti/GroupTheory/Perm/Basic.lean.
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

public import Mathlib.Data.Int.Cast.Basic
public import Mathlib.Dynamics.PeriodicPts.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.GroupTheory.Perm.Cycle.Basic
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.ViaEmbedding
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases

/-!
# Elementary facts about permutations

This file records general-purpose facts about permutations: a map intertwining two permutations
intertwines their integer powers (`Function.Semiconj.perm_zpow_right`), a transposition
preserves the complement of a set containing neither of its swapped points, an identity between
transpositions,
a permutation transporting two points outside a fixed set to another such pair,
the values of the three-cycle written as a product of two transpositions sharing a point,
a characterization of permutations with a unique fixed point, functions constant on a permutation
orbit, the orbit relation of an involution, a positive-power representative of a relation inside a
periodic orbit, a function whose difference `z ↦ c (σ⁻¹ z) - c z` joins points in the same orbit
(`Equiv.Perm.SameCycle.exists_comp_symm_sub_eq`, `Equiv.Perm.exists_comp_symm_sub_eq_sum`), a
transposition forming one cycle on a `Fin 2` fibre over `Fin 1`, a
permutation transported along an injection, the combination of two
permutations transported along injections with disjoint ranges, a fiber-preserving permutation
carrying one finite family to another with the same equality pattern
(`TauCeti.exists_perm_apply_eq_of_eq_iff`), the fact that a permutation
is a single cycle on each of its own orbits, the transport of its cycles along an equivalence of
types, transport of cycle quotients along conjugating equivalences, and the factorization of an
invariant function through a map on whose fibres the permutation is a single cycle, also stated
for the difference `x ↦ c (σ⁻¹ x) - c x` (`Equiv.Perm.forall_comp_symm_sub_eq_zero_iff`), and a
correction by a power of a cycle for a permutation commuting with it. The set of points on the
cycle through `x` has `Function.minimalPeriod σ x` elements, counted by `Set.ncard`
(`Equiv.Perm.ncard_setOf_sameCycle`, and `Equiv.Perm.minimalPeriod_eq_natCard_of_forall_sameCycle`
for a single cycle through every point). Points over distinct classes of the cycle quotient are
distinct (`Equiv.Perm.ne_of_sameCycle_out`), every such class is nonempty
(`Equiv.Perm.card_sameCycle_out_pos`), and precomposing with `σ` does not change a sum over a
`σ`-orbit (`Equiv.Perm.sum_filter_sameCycle_comp`). It also identifies functions invariant under a
permutation with functions on its cycle quotient (`TauCeti.invariantColouringEquiv`). Finally, right
multiplication by `a` is a single cycle on the whole group exactly when `a` generates it
(`Equiv.isCycleOn_mulRight_univ_iff`). Alternating a signed sum over permutations a second time,
along a sign-preserving map of permutation groups, multiplies it by the number of permutations
alternated over (`TauCeti.sum_sign_smul_sum_sign_smul_eq_card_nsmul`), and a signed sum over the
permutations of `Fin (n + 1)` evaluated on a tuple `Fin.cons x w` expands along the slot that
receives `x` (`TauCeti.sum_sign_smul_cons_comp_eq_sum_insertNth`), or along the entry moved to the
front or to any other slot (`TauCeti.sum_sign_smul_comp_eq_sum_cons_removeNth`,
`TauCeti.sum_sign_smul_comp_eq_sum_insertNth_removeNth`). Removing a pair `{a, σ a}` from an
involution `σ` by left multiplication with `Equiv.swap a (σ a)` leaves an involution that agrees
with `σ` off the pair (`Function.Involutive.swap_mul`,
`Function.Involutive.swap_mul_apply_eq_self_or`), and multiplying back on the right recovers `σ`
(`Function.Involutive.swap_mul_mul_swap`). An involutive permutation of an infinite type has
infinitely many cycles (`Equiv.Perm.infinite_quotient_sameCycle_of_involutive`). A permutation of a
finite type sends as many points into a set as out of it
(`Equiv.Perm.card_filter_not_and_apply_eq`), and the total decrease of a natural-number valued
function along it equals the total increase (`Equiv.Perm.sum_tsub_comp_eq_sum_comp_tsub`).
-/

public section

namespace Function.Semiconj

variable {α γ : Type*} {σ : Equiv.Perm α} {τ : Equiv.Perm γ} {g : α → γ}

end Function.Semiconj

namespace Equiv.Perm.SameCycle

variable {α : Type*} {β : Sort*} {σ : Equiv.Perm α} {x y : α} {f : α → β}

variable {γ : Type*} {τ : Equiv.Perm γ} {g : α → γ}

/-- If a periodic point `x` of `σ` shares its orbit with `y`, some positive natural power of `σ`
carries `x` to `y`. -/
theorem exists_pos_pow_eq_of_mem_periodicPts (h : σ.SameCycle x y)
    (hx : x ∈ Function.periodicPts (σ : α → α)) : ∃ j : ℕ, 0 < j ∧ (σ ^ j) x = y := by
  obtain ⟨k, hk⟩ := h
  have hperiod : MulAction.period σ x = Function.minimalPeriod (σ : α → α) x :=
    MulAction.period_eq_minimalPeriod
  have hpos : 0 < MulAction.period σ x :=
    hperiod ▸ Function.minimalPeriod_pos_of_mem_periodicPts hx
  have hnonneg : 0 ≤ k % (MulAction.period σ x : ℤ) :=
    Int.emod_nonneg k (by exact_mod_cast hpos.ne')
  refine ⟨(k % (MulAction.period σ x : ℤ)).toNat + MulAction.period σ x, by omega, ?_⟩
  have hred : σ ^ (k % (MulAction.period σ x : ℤ) + (MulAction.period σ x : ℤ)) • x = y := by
    rw [MulAction.zpow_add_period_smul, MulAction.zpow_mod_period_smul]
    exact hk
  rw [Equiv.Perm.smul_def] at hred
  rw [← zpow_natCast, Nat.cast_add, Int.toNat_of_nonneg hnonneg]
  exact hred

end Equiv.Perm.SameCycle

namespace TauCeti

end TauCeti

namespace Equiv.Perm

variable {α : Type*} (σ : Equiv.Perm α)

end Equiv.Perm

namespace Equiv

end Equiv

namespace Equiv

section CycleQuotient

open Equiv.Perm

end CycleQuotient

end Equiv

namespace TauCeti

open Equiv Equiv.Perm

variable {α σ : Type*}

/-- Two points of an involutive permutation lie in one cycle exactly when they coincide or
one is the image of the other. -/
theorem _root_.Function.Involutive.sameCycle_iff {α : Type*} {f : Equiv.Perm α}
    (hf : Function.Involutive f) (x y : α) :
    f.SameCycle x y ↔ x = y ∨ x = f y := by
  constructor
  · intro h
    obtain ⟨i, hi⟩ := h.symm
    rcases Equiv.Perm.zpow_apply_eq_of_apply_apply_eq_self (f := f) (x := y) (hf y) i with h | h
    · exact Or.inl (hi.symm.trans h)
    · exact Or.inr (hi.symm.trans h)
  · rintro (rfl | rfl)
    · exact Equiv.Perm.SameCycle.rfl
    · exact ⟨1, by simpa using hf y⟩

/-- An involutive permutation of an infinite type has infinitely many orbits, since each orbit has
at most two points. -/
theorem _root_.Equiv.Perm.infinite_quotient_sameCycle_of_involutive {α : Type*} [Infinite α]
    {f : Equiv.Perm α} (hf : Function.Involutive f) :
    Infinite (Quotient (Equiv.Perm.SameCycle.setoid f)) := by
  by_contra hQ
  rw [not_infinite_iff_finite] at hQ
  obtain ⟨q, hq⟩ := Finite.exists_infinite_fiber
    (Quotient.mk (Equiv.Perm.SameCycle.setoid f) : α → _)
  refine (Set.infinite_coe_iff.mp hq) ((Set.toFinite {q.out, f q.out}).subset fun a ha => ?_)
  have hq' : f.SameCycle q.out a :=
    Quotient.exact (s := Equiv.Perm.SameCycle.setoid f) (q.out_eq.trans ha.symm)
  exact (hf.sameCycle_iff a q.out).mp hq'.symm

variable {α : Type*} [Fintype α] [DecidableEq α]

end TauCeti

/-! ### Removing a transposition from an involution -/

namespace Function.Involutive

open Equiv (Perm)

variable {α : Type*} [DecidableEq α] {σ : Perm α}

end Function.Involutive
