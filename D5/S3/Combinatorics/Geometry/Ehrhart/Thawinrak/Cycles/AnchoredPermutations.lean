/- GID: D5/S3/Combinatorics/Geometry/Ehrhart/Thawinrak/Cycles/AnchoredPermutations
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Anchored Permutations for the decorated-permutation Ehrhart coefficient formula. -/

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

set_option autoImplicit false

namespace ThawinrakCycles

open Equiv Equiv.Perm
open scoped BigOperators

/-- On the ordered block with least label 0, the orbit of 0 is a two-cycle. -/
def IsAnchored {r : ℕ} (σ : Perm (Fin (r + 2))) : Prop :=
  σ 0 ≠ 0 ∧ σ (σ 0) = 0

abbrev Anchored (r : ℕ) := {σ : Perm (Fin (r + 2)) // IsAnchored σ}

def Remaining {r : ℕ} (b : Fin (r + 1)) (i : Fin (r + 2)) : Prop :=
  i ≠ 0 ∧ i ≠ b.succ

instance {r : ℕ} (b : Fin (r + 1)) : DecidablePred (Remaining b) :=
  fun i => inferInstanceAs (Decidable (i ≠ 0 ∧ i ≠ b.succ))

noncomputable def remainingEquiv {r : ℕ} (b : Fin (r + 1)) :
    Fin r ≃ Subtype (Remaining b) :=
  Equiv.ofBijective
    (fun i => ⟨(b.succAbove i).succ, Fin.succ_ne_zero _, fun h =>
      b.succAbove_ne i (Fin.succ_injective _ h)⟩) (by
      constructor
      · intro i j h
        exact b.succAbove_right_injective (Fin.succ_injective _ (congrArg Subtype.val h))
      · rintro ⟨i, hi⟩
        have hne : i ≠ 0 := hi.1
        have he : ∃ j : Fin (r + 1), j.succ = i := by
          refine Fin.cases ?_ (fun j _ => ⟨j, rfl⟩) i hne
          exact fun h => False.elim (h rfl)
        obtain ⟨j, rfl⟩ := he
        obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq
          (show j ≠ b from fun e => hi.2 (congrArg Fin.succ e))
        exact ⟨k, Subtype.ext (congrArg Fin.succ hk)⟩)

noncomputable def insertAnchor {r : ℕ} (b : Fin (r + 1)) (ρ : Perm (Fin r)) :
    Perm (Fin (r + 2)) :=
  swap 0 b.succ * ρ.extendDomain (remainingEquiv b)

@[simp] theorem insertAnchor_zero {r : ℕ} (b : Fin (r + 1)) (ρ : Perm (Fin r)) :
    insertAnchor b ρ 0 = b.succ := by
  simp [insertAnchor, mul_apply, extendDomain_apply_not_subtype ρ _ (show ¬Remaining b 0 from
    fun h => h.1 rfl)]

@[simp] theorem insertAnchor_partner {r : ℕ} (b : Fin (r + 1)) (ρ : Perm (Fin r)) :
    insertAnchor b ρ b.succ = 0 := by
  simp [insertAnchor, mul_apply, extendDomain_apply_not_subtype ρ _ (show ¬Remaining b b.succ from
    fun h => h.2 rfl)]

@[simp] theorem insertAnchor_remaining {r : ℕ} (b : Fin (r + 1)) (ρ : Perm (Fin r))
    (i : Fin r) :
    insertAnchor b ρ (remainingEquiv b i) = remainingEquiv b (ρ i) := by
  rw [insertAnchor, mul_apply, extendDomain_apply_image]
  exact swap_apply_of_ne_of_ne (remainingEquiv b (ρ i)).2.1 (remainingEquiv b (ρ i)).2.2

theorem remaining_iff {r : ℕ} {b : Fin (r + 1)} {σ : Perm (Fin (r + 2))}
    (h₀ : σ 0 = b.succ) (hb : σ b.succ = 0) (i : Fin (r + 2)) :
    Remaining b (σ i) ↔ Remaining b i := by
  unfold Remaining
  calc
    (σ i ≠ 0 ∧ σ i ≠ b.succ) ↔ (σ i ≠ σ b.succ ∧ σ i ≠ σ 0) := by
      rw [hb, h₀]
    _ ↔ (i ≠ 0 ∧ i ≠ b.succ) := by simp only [σ.injective.ne_iff, and_comm]

noncomputable def removeAnchor {r : ℕ} {b : Fin (r + 1)} (σ : Perm (Fin (r + 2)))
    (h₀ : σ 0 = b.succ) (hb : σ b.succ = 0) : Perm (Fin r) :=
  (remainingEquiv b).symm.permCongr (σ.subtypePerm (remaining_iff h₀ hb))

theorem removeAnchor_apply {r : ℕ} {b : Fin (r + 1)} (σ : Perm (Fin (r + 2)))
    (h₀ : σ 0 = b.succ) (hb : σ b.succ = 0) (i : Fin r) :
    (remainingEquiv b (removeAnchor σ h₀ hb i)).val = σ (remainingEquiv b i) := by
  simp [removeAnchor, Equiv.permCongr_def, Equiv.Perm.subtypePerm_apply]

theorem insert_remove {r : ℕ} {b : Fin (r + 1)} (σ : Perm (Fin (r + 2)))
    (h₀ : σ 0 = b.succ) (hb : σ b.succ = 0) :
    insertAnchor b (removeAnchor σ h₀ hb) = σ := by
  ext i
  by_cases hi : i = 0
  · subst i
    simp [h₀]
  by_cases hib : i = b.succ
  · subst i
    simp [hb]
  obtain ⟨j, hj⟩ := (remainingEquiv b).surjective ⟨i, hi, hib⟩
  have he : (remainingEquiv b j).val = i := congrArg Subtype.val hj
  rw [← he, insertAnchor_remaining, removeAnchor_apply]

theorem remove_insert {r : ℕ} (b : Fin (r + 1)) (ρ : Perm (Fin r)) :
    removeAnchor (insertAnchor b ρ) (insertAnchor_zero b ρ) (insertAnchor_partner b ρ) = ρ := by
  apply Equiv.ext
  intro i
  apply (remainingEquiv b).injective
  apply Subtype.ext
  rw [removeAnchor_apply, insertAnchor_remaining]

/-- The permutation is recovered from the partner of zero and the permutation on the remaining
labels, with the remaining labels relabeled by the increasing injection. -/
noncomputable def anchoredEquiv (r : ℕ) :
    (Fin (r + 1) × Perm (Fin r)) ≃ Anchored r :=
  Equiv.ofBijective
    (fun p => ⟨insertAnchor p.1 p.2, by
      unfold IsAnchored
      rw [insertAnchor_zero, insertAnchor_partner]
      exact ⟨Fin.succ_ne_zero _, rfl⟩⟩) (by
      constructor
      · rintro ⟨b, ρ⟩ ⟨c, τ⟩ h
        have he : insertAnchor b ρ = insertAnchor c τ := congrArg Subtype.val h
        have hbc : b = c := by
          have hz := DFunLike.congr_fun he 0
          simpa only [insertAnchor_zero, Fin.succ_inj] using hz
        subst c
        congr 1
        apply Equiv.ext
        intro i
        apply (remainingEquiv b).injective
        apply Subtype.ext
        simpa only [insertAnchor_remaining] using DFunLike.congr_fun he (remainingEquiv b i).val
      · rintro ⟨σ, hne, htwo⟩
        obtain ⟨b, h₀⟩ : ∃ b : Fin (r + 1), σ 0 = b.succ := by
          revert hne
          exact Fin.cases (fun h => False.elim (h rfl)) (fun b _ => ⟨b, rfl⟩) (σ 0)
        have hb : σ b.succ = 0 := h₀ ▸ htwo
        exact ⟨(b, removeAnchor σ h₀ hb), Subtype.ext (insert_remove σ h₀ hb)⟩)

noncomputable instance (r : ℕ) : Fintype (Anchored r) :=
  Fintype.ofEquiv _ (anchoredEquiv r)

/-- All cycle lengths, including a separate 1 for each fixed label. -/
def cycleLengths {r : ℕ} (ρ : Perm (Fin r)) : Multiset ℕ := ρ.partition.parts

theorem cycleLengths_eq {r : ℕ} (ρ : Perm (Fin r)) :
    cycleLengths ρ = ρ.cycleType + Multiset.replicate (r - ρ.cycleType.sum) 1 := by
  rw [cycleLengths, Equiv.Perm.parts_partition, Fintype.card_fin, Equiv.Perm.sum_cycleType]

theorem cycleType_insertAnchor {r : ℕ} (b : Fin (r + 1)) (ρ : Perm (Fin r)) :
    (insertAnchor b ρ).cycleType = 2 ::ₘ ρ.cycleType := by
  have hd : Disjoint (swap 0 b.succ) (ρ.extendDomain (remainingEquiv b)) := by
    rw [disjoint_iff_eq_or_eq]
    intro i
    by_cases hi : Remaining b i
    · exact Or.inl (swap_apply_of_ne_of_ne hi.1 hi.2)
    · exact Or.inr (extendDomain_apply_not_subtype _ _ hi)
  rw [insertAnchor, hd.cycleType_mul, cycleType_extendDomain,
    isSwap_iff_cycleType.mp ⟨0, b.succ, (Fin.succ_ne_zero b).symm, rfl⟩]
  exact Multiset.singleton_add _ _

theorem cycleLengths_insertAnchor {r : ℕ} (b : Fin (r + 1)) (ρ : Perm (Fin r)) :
    cycleLengths (insertAnchor b ρ) = 2 ::ₘ cycleLengths ρ := by
  rw [cycleLengths_eq, cycleLengths_eq, cycleType_insertAnchor, Multiset.sum_cons,
    show r + 2 - (2 + ρ.cycleType.sum) = r - ρ.cycleType.sum by omega,
    Multiset.cons_add]

/-- Erase the single anchored occurrence of length two, retaining all other cycles. -/
def remainingLengths {r : ℕ} (σ : Anchored r) : Multiset ℕ :=
  (cycleLengths σ.val).erase 2

theorem remainingLengths_anchoredEquiv {r : ℕ} (b : Fin (r + 1)) (ρ : Perm (Fin r)) :
    remainingLengths (anchoredEquiv r (b, ρ)) = cycleLengths ρ := by
  change (cycleLengths (insertAnchor b ρ)).erase 2 = _
  rw [cycleLengths_insertAnchor, Multiset.erase_cons_head]

def cycleWeight {R : Type*} [CommSemiring R] (f : ℕ → R) (m : Multiset ℕ) : R :=
  (m.map f).prod

theorem anchored_weighted_sum {R : Type*} [CommSemiring R] (r : ℕ)
    (w : R) (f : ℕ → R) :
    (∑ σ : Anchored r, w * cycleWeight f (remainingLengths σ)) =
      (r + 1 : R) * w * (∑ ρ : Perm (Fin r), cycleWeight f (cycleLengths ρ)) := by
  classical
  calc
    _ = ∑ p : Fin (r + 1) × Perm (Fin r), w * cycleWeight f (remainingLengths (anchoredEquiv r p)) :=
      ((anchoredEquiv r).sum_comp _).symm
    _ = ∑ p : Fin (r + 1) × Perm (Fin r), w * cycleWeight f (cycleLengths p.2) := by
      apply Finset.sum_congr rfl
      rintro ⟨b, ρ⟩ _
      rw [remainingLengths_anchoredEquiv]
    _ = _ := by
      rw [Fintype.sum_prod_type]
      simp [← Finset.mul_sum, nsmul_eq_mul, mul_assoc]


end ThawinrakCycles
