/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Cycles/FixedDemand
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Fixed Demand for the decorated-permutation Ehrhart coefficient formula. -/

import D5.S3.Combinatorics.Geometry.Ehrhart.Thawinrak.Cycles.AnchoredPermutations
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.BigOperators

set_option autoImplicit false

namespace ThawinrakCycles

open Equiv Equiv.Perm Finset
open scoped BigOperators

abbrev Fiber {L : Type*} {n : ℕ} (a : Fin n → L) (l : L) := {x : Fin n // a x = l}

/-- An assignment remembers the labeled blocks, including the block of unused letters. -/
def Assignments {L : Type*} (s : L → ℕ) (n : ℕ) :=
  {a : Fin n → L // ∀ l, Nat.card (Fiber a l) = s l}

noncomputable instance {L : Type*} [Fintype L] (s : L → ℕ) (n : ℕ) :
    Fintype (Assignments s n) := by
  classical
  exact Subtype.fintype _

/-- This relabeling places the least letter of a nonempty block at index zero. -/
noncomputable def orderedFiber {L : Type*} (s : L → ℕ) {n : ℕ}
    (a : Assignments s n) (l : L) : Fin (s l) ≃o Fiber a.val l := by
  classical
  apply Fintype.orderIsoFinOfCardEq (Fiber a.val l)
  simpa only [Nat.card_eq_fintype_card] using a.prop l

theorem orderedFiber_zero_le {L : Type*} (s : L → ℕ) {n : ℕ}
    (a : Assignments s n) (l : L) (h : 0 < s l) (x : Fiber a.val l) :
    orderedFiber s a l ⟨0, h⟩ ≤ x := by
  rw [← (orderedFiber s a l).apply_symm_apply x]
  exact (orderedFiber s a l).monotone (Nat.zero_le _)

abbrev Layout {L : Type*} (s : L → ℕ) (n : ℕ) := (Σ l : L, Fin (s l)) ≃ Fin n

/-- Restrict a slot numbering to a single block. -/
noncomputable def layoutBlock {L : Type*} {s : L → ℕ} {n : ℕ} (e : Layout s n)
    (a : Fin n → L) (h : ∀ x, (e.symm x).1 = a x) (l : L) :
    Fin (s l) ≃ Fiber a l :=
  Equiv.ofBijective (fun i => ⟨e ⟨l, i⟩, by simpa using (h (e ⟨l, i⟩)).symm⟩) (by
    constructor
    · intro i j hij
      have he : (⟨l, i⟩ : Σ l : L, Fin (s l)) = ⟨l, j⟩ :=
        e.injective (congrArg Subtype.val hij)
      simpa using he
    · rintro ⟨x, hx⟩
      have hp := (h x).trans hx
      refine ⟨Fin.cast (congrArg s hp) (e.symm x).2, Subtype.ext ?_⟩
      change e _ = x
      apply e.eq_symm_apply.mp
      generalize e.symm x = y at hp ⊢
      rcases y with ⟨j, i⟩
      cases hp
      rfl)

def layoutAssignment {L : Type*} {s : L → ℕ} {n : ℕ} (e : Layout s n) :
    Assignments s n :=
  ⟨fun x => (e.symm x).1, fun l =>
    (Nat.card_congr (layoutBlock e _ (fun _ => rfl) l).symm).trans (Nat.card_fin _)⟩

/-- The fiber of a labeled partition is exactly the independent numberings of its blocks. -/
noncomputable def layoutFiberEquiv {L : Type*} {s : L → ℕ} {n : ℕ} (a : Assignments s n) :
    {e : Layout s n // layoutAssignment e = a} ≃ (∀ l, Fin (s l) ≃ Fiber a.val l) where
  toFun e l := layoutBlock e.val a.val (fun x => congrFun (congrArg Subtype.val e.prop) x) l
  invFun f := ⟨(Equiv.sigmaCongrRight f).trans (Equiv.sigmaFiberEquiv a.val),
    Subtype.ext (funext (fun x => rfl))⟩
  left_inv e := by
    apply Subtype.ext
    apply Equiv.ext
    rintro ⟨l, i⟩
    rfl
  right_inv f := by
    funext l
    apply Equiv.ext
    intro i
    rfl

theorem assignments_card_mul {L : Type*} [Fintype L] (s : L → ℕ) (n : ℕ)
    (hn : (∑ l, s l) = n) :
    Fintype.card (Assignments s n) * (∏ l, (s l).factorial) = n.factorial := by
  classical
  have hslots : Fintype.card (Σ l : L, Fin (s l)) = n := by
    simpa [Fintype.card_sigma] using hn
  let e : (Σ l : L, Fin (s l)) ≃ Fin n := Fintype.equivFinOfCardEq hslots
  have hLayout : Fintype.card (Layout s n) = n.factorial := by
    rw [Fintype.card_equiv e, hslots]
  calc
    _ = ∑ _a : Assignments s n, ∏ l, (s l).factorial := by simp
    _ = ∑ a : Assignments s n, Fintype.card {e : Layout s n // layoutAssignment e = a} := by
      apply sum_congr rfl
      intro a _
      rw [Fintype.card_congr (layoutFiberEquiv a), Fintype.card_pi]
      apply prod_congr rfl
      intro l _
      rw [Fintype.card_equiv (orderedFiber s a l).toEquiv, Fintype.card_fin]
    _ = _ := by
      rw [← Fintype.card_sigma, Fintype.card_congr (Equiv.sigmaFiberEquiv (@layoutAssignment L s n)), hLayout]

/-- Each block permutation, relabeled using the increasing enumeration, acts on its own
fiber. This recovers exactly the global permutations preserving the assignment. -/
noncomputable def blockPermEquiv {L : Type*} {s : L → ℕ} {n : ℕ} (a : Assignments s n) :
    (∀ l, Perm (Fin (s l))) ≃ {σ : Perm (Fin n) // ∀ x, a.val (σ x) = a.val x} := by
  classical
  let e : Layout s n :=
    (Equiv.sigmaCongrRight (fun l => (orderedFiber s a l).toEquiv)).trans
      (Equiv.sigmaFiberEquiv a.val)
  have he' (l : L) (i : Fin (s l)) : e ⟨l, i⟩ = (orderedFiber s a l i).val := rfl
  let join (p : ∀ l, Perm (Fin (s l))) : Perm (Fin n) :=
    e.permCongr (Perm.sigmaCongrRight p)
  have join_apply (p : ∀ l, Perm (Fin (s l))) (l : L) (i : Fin (s l)) :
      join p (e ⟨l, i⟩) = e ⟨l, p l i⟩ := by simp [join, Equiv.permCongr_def]
  have preserves (p : ∀ l, Perm (Fin (s l))) (x : Fin n) : a.val (join p x) = a.val x := by
    obtain ⟨⟨l, i⟩, rfl⟩ := e.surjective x
    rw [join_apply, he', he']
    exact ((orderedFiber s a l) (p l i)).prop.trans ((orderedFiber s a l) i).prop.symm
  let split (σ : {σ : Perm (Fin n) // ∀ x, a.val (σ x) = a.val x}) (l : L) :
      Perm (Fin (s l)) :=
    (orderedFiber s a l).symm.toEquiv.permCongr
      (σ.val.subtypePerm (fun x => by rw [σ.prop x]))
  have split_apply (σ : {σ : Perm (Fin n) // ∀ x, a.val (σ x) = a.val x}) (l : L)
      (i : Fin (s l)) : e ⟨l, split σ l i⟩ = σ.val (e ⟨l, i⟩) := by
    rw [he', he']
    simp [split, Equiv.permCongr_def, Equiv.Perm.subtypePerm_apply]
  refine
    { toFun := fun p => ⟨join p, preserves p⟩
      invFun := split
      left_inv := fun p => ?_
      right_inv := fun σ => ?_ }
  · funext l
    apply Equiv.ext
    intro i
    have h := split_apply ⟨join p, preserves p⟩ l i
    rw [join_apply] at h
    simpa using e.injective h
  · apply Subtype.ext
    apply Equiv.ext
    intro x
    obtain ⟨⟨l, i⟩, rfl⟩ := e.surjective x
    exact (join_apply (split σ) l i).trans (split_apply σ l i)

/-- If the normalized block factors are known, their product counts all labeled assemblies
with the prescribed sizes after the internal factorials cancel. -/
theorem fixed_demand_weighted_product {L R : Type*} [Fintype L] [DecidableEq L] [CommSemiring R]
    (s : L → ℕ) (n : ℕ) (hn : (∑ l, s l) = n)
    (D : L → Type*) [∀ l, Fintype (D l)] (weight : ∀ l, D l → R) (factor : L → R)
    (hfactor : ∀ l, (∑ d : D l, weight l d) = ((s l).factorial : R) * factor l) :
    (∑ _a : Assignments s n, ∑ d : ∀ l, D l, ∏ l, weight l (d l)) =
      (n.factorial : R) * ∏ l, factor l := by
  classical
  rw [show (∑ d : ∀ l, D l, ∏ l, weight l (d l)) = ∏ l, ∑ d : D l, weight l d by
    exact (Fintype.prod_sum _).symm]
  simp_rw [hfactor]
  rw [prod_mul_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_assoc, ← Nat.cast_prod,
    ← Nat.cast_mul, assignments_card_mul s n hn]


end ThawinrakCycles
