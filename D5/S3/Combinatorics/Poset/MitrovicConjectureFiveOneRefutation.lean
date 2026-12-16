/- GID: D5/S3/Combinatorics/Poset/MitrovicConjectureFiveOneRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Poset/MitrovicConjectureFiveOneRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Powerset]
   utility: kind=bounded-enumeration; basis=refutes=gid:D5/S3/Combinatorics/Poset/MitrovicConjectureFiveOneRefutation.claim; result=D5/S3/Combinatorics/Poset/MitrovicConjectureFiveOneRefutation.result; claim=D5/S3/Combinatorics/Poset/MitrovicConjectureFiveOneRefutation.claim
   digest: Mitrović’s Conjecture 5.1 fails on the increasing listing of two descending parity chains. -/

import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Finset.Order
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Order.Defs.Unbundled

/-! Mitrović, *Linear function of a poset*, arXiv:2504.20975v1, Conjecture 5.1.

A border is indexed by the position it follows, starting at zero. The decreasing
chains on the odd and even labels give a reversing listing with Euler character zero. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Poset.MitrovicConjectureFiveOneRefutation

universe u

private abbrev Cuts (n : ℕ) := Finset (Fin (n - 1))

/-- A cut at index c follows the position c. Positions and cuts are zero-based. -/
private def SameBlock {n : ℕ} (T : Cuts n) (i j : Fin n) : Prop :=
  ∀ c ∈ T, (i.val ≤ c.val ↔ j.val ≤ c.val)

private theorem sameBlock_equivalence {n : ℕ} (T : Cuts n) : Equivalence (SameBlock T) where
  refl _ _ _ := Iff.rfl
  symm h c hc := (h c hc).symm
  trans hij hjk c hc := (hij c hc).trans (hjk c hc)

private theorem sameBlock_iff_no_cut {n : ℕ} {T : Cuts n} {i j : Fin n} (hij : i ≤ j) :
    SameBlock T i j ↔ ¬ ∃ c ∈ T, i.val ≤ c.val ∧ c.val < j.val := by
  constructor
  · rintro h ⟨c, hc, hi, hj⟩
    exact (Nat.not_le_of_gt hj) ((h c hc).mp hi)
  · intro h c hc
    exact ⟨fun hi => Nat.le_of_not_gt (fun hj => h ⟨c, hc, hi, hj⟩),
      fun hj => Nat.le_trans hij hj⟩

private abbrev BlockPosition {n : ℕ} (T : Cuts n) (a : Fin n) :=
  {i : Fin n // SameBlock T a i}

private abbrev InducedBlock {n : ℕ} {α : Type u} (ω : Fin n ≃ α) (T : Cuts n) (a : Fin n) :=
  {x : α // SameBlock T a (ω.symm x)}

/-- The bijective listing restricted to a consecutive block and its induced subposet. -/
private def blockListing {n : ℕ} {α : Type u} (ω : Fin n ≃ α) (T : Cuts n) (a : Fin n) :
    BlockPosition T a ≃ InducedBlock ω T a where
  toFun i := ⟨ω i.val, by simpa only [Equiv.symm_apply_apply] using i.property⟩
  invFun x := ⟨ω.symm x.val, x.property⟩
  left_inv i := Subtype.ext (ω.symm_apply_apply i.val)
  right_inv x := Subtype.ext (ω.apply_symm_apply x.val)

/-- Every consecutive induced block is listed in a linear extension of its order. -/
private def Compatible {n : ℕ} {α : Type u} (r : α → α → Prop) (ω : Fin n ≃ α)
    (T : Cuts n) : Prop :=
  ∀ (a : Fin n) (i j : BlockPosition T a), i.val < j.val →
    ¬ r (blockListing ω T a j).val (blockListing ω T a i).val

/-- Every reversed pair is separated by an internal cut. -/
private def Hits {n : ℕ} {α : Type u} (r : α → α → Prop) (ω : Fin n ≃ α)
    (T : Cuts n) : Prop :=
  ∀ i j : Fin n, i < j → r (ω j) (ω i) →
    ∃ c ∈ T, i.val ≤ c.val ∧ c.val < j.val

private theorem compatible_iff_hits {n : ℕ} {α : Type u} (r : α → α → Prop)
    (ω : Fin n ≃ α) (T : Cuts n) : Compatible r ω T ↔ Hits r ω T := by
  classical
  constructor
  · intro h i j hij hr
    by_contra hmiss
    have hsame := (sameBlock_iff_no_cut (le_of_lt hij)).mpr hmiss
    exact h i ⟨i, (sameBlock_equivalence T).refl i⟩ ⟨j, hsame⟩ hij hr
  · intro h a i j hij hr
    have hsame := (sameBlock_equivalence T).trans ((sameBlock_equivalence T).symm i.property)
      j.property
    exact (sameBlock_iff_no_cut (le_of_lt hij)).mp hsame (h i.val j.val hij hr)

private noncomputable def compatibleCuts {n : ℕ} {α : Type u}
    (r : α → α → Prop) (ω : Fin n ≃ α) : Finset (Cuts n) :=
  @Finset.filter _ (Compatible r ω) (Classical.decPred _) Finset.univ

private def Minimal {n : ℕ} (F : Finset (Cuts n)) (T : Cuts n) : Prop :=
  T ∈ F ∧ ∀ U : Cuts n, U ⊆ T → U ∈ F → T ⊆ U

private def Reversing {n : ℕ} (F : Finset (Cuts n)) : Prop :=
  ∀ c : Fin (n - 1), ∃ T : Cuts n, Minimal F T ∧ c ∈ T

private def signedSum {n : ℕ} (F : Finset (Cuts n)) : ℤ :=
  ∑ T ∈ F, (-1 : ℤ) ^ (n - 1 - T.card)

/-- Conjecture 5.1 for a finite poset transported to the indices of its listing. -/
def claim : Prop :=
  ∀ (n : ℕ) (r : Fin n → Fin n → Prop) [IsPartialOrder (Fin n) r],
    Reversing (compatibleCuts r (Equiv.refl (Fin n))) →
      signedSum (compatibleCuts r (Equiv.refl (Fin n))) ≠ 0

private def parityOrder (i j : Fin 5) : Prop := j.val ≤ i.val ∧ i.val % 2 = j.val % 2

private theorem parityPartialOrder : IsPartialOrder (Fin 5) parityOrder where
  refl _ := ⟨Nat.le_refl _, rfl⟩
  trans _ _ _ hij hjk := ⟨Nat.le_trans hjk.1 hij.1, hij.2.trans hjk.2⟩
  antisymm _ _ hij hji := Fin.ext (Nat.le_antisymm hji.1 hij.1)

private def minimalCuts : Finset (Cuts 5) := {{0, 2}, {1, 2}, {1, 3}}

private def allCuts : Finset (Cuts 5) :=
  {{0, 2}, {1, 2}, {1, 3}, {0, 1, 2}, {0, 1, 3}, {0, 2, 3}, {1, 2, 3}, {0, 1, 2, 3}}

private instance : DecidableRel parityOrder := fun i j => by
  unfold parityOrder
  infer_instance

private instance (T : Finset (Fin 4)) : Decidable (Hits parityOrder (Equiv.refl (Fin 5)) T) := by
  unfold Hits
  infer_instance

private theorem hits_iff_mem_allCuts :
    ∀ T : Cuts 5, Hits parityOrder (Equiv.refl (Fin 5)) T ↔ T ∈ allCuts := by
  decide

private theorem compatibleCuts_eq : compatibleCuts parityOrder (Equiv.refl (Fin 5)) = allCuts := by
  ext T
  simpa only [compatibleCuts, Finset.mem_filter, Finset.mem_univ, true_and,
    compatible_iff_hits] using hits_iff_mem_allCuts T

private instance (T : Cuts 5) : Decidable (Minimal allCuts T) := by
  unfold Minimal
  infer_instance

private theorem minimal_iff_mem_minimalCuts : ∀ T : Cuts 5, Minimal allCuts T ↔ T ∈ minimalCuts := by
  decide

private theorem minimal_cover : ∀ c : Fin 4, ∃ T ∈ minimalCuts, c ∈ T := by
  decide

private theorem parityReversing : Reversing (compatibleCuts parityOrder (Equiv.refl (Fin 5))) := by
  rw [compatibleCuts_eq]
  intro c
  obtain ⟨T, hT, hc⟩ := minimal_cover c
  exact ⟨T, (minimal_iff_mem_minimalCuts T).mpr hT, hc⟩

private theorem paritySignedSum : signedSum (compatibleCuts parityOrder (Equiv.refl (Fin 5))) = 0 := by
  rw [compatibleCuts_eq]
  decide

/-- The increasing listing of two descending parity chains refutes Conjecture 5.1. -/
theorem result : ¬ claim := by
  intro h
  exact @h 5 parityOrder parityPartialOrder parityReversing paritySignedSum

end D5.S3.Combinatorics.Poset.MitrovicConjectureFiveOneRefutation
