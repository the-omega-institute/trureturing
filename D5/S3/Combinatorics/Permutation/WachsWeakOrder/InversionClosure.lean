/- GID: D5/S3/Combinatorics/Permutation/WachsWeakOrder/InversionClosure
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Permutation/WachsWeakOrder/InversionClosure
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Cotransitive forward relations and permutation rankings of their closures. -/

import Mathlib.Data.Finset.Sort
import Mathlib.Logic.Relation
import Mathlib.Order.RelClasses

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-! Ranking lemmas from the separate D5.S3.Combinatorics.Permutation.WachsWeakOrder.InversionClosure proof. -/

namespace D5.S3.Combinatorics.Permutation.WachsWeakOrder.InversionClosure

open Relation

section Closure

variable {B : Type*} [LinearOrder B]

/-- An edge spanning an intermediate index can be split on at least one side. -/
def CoTransitive (F : B → B → Prop) : Prop :=
  ∀ ⦃a b c⦄, a < b → b < c → F a c → F a b ∨ F b c

theorem closure_forward {F : B → B → Prop} (hF : ∀ ⦃a b⦄, F a b → a < b)
    {a b : B} (hab : TransGen F a b) : a < b := by
  induction hab with
  | single h => exact hF h
  | tail _ h ih => exact ih.trans (hF h)

/-- Co-transitivity survives transitive closure for forward edges. -/
theorem closure_coTransitive {F : B → B → Prop}
    (hco : CoTransitive F) :
    CoTransitive (TransGen F) := by
  intro a b c hab hbc hac
  induction hac with
  | single h =>
    exact (hco hab hbc h).imp TransGen.single TransGen.single
  | @tail d c had hdc ih =>
    rcases lt_trichotomy b d with hbd | rfl | hdb
    · exact (ih hbd).imp_right (fun h => h.tail hdc)
    · exact Or.inl had
    · rcases hco hdb hbc hdc with hdb' | hbc'
      · exact Or.inl (had.tail hdb')
      · exact Or.inr (.single hbc')

/-- Ascending comparison in the order specified by the proposed inversion set. -/
def RankLT (C : B → B → Prop) (a b : B) : Prop :=
  (a < b ∧ ¬ C a b) ∨ (b < a ∧ C b a)

theorem rankLT_trans {C : B → B → Prop}
    (ht : ∀ ⦃a b c⦄, C a b → C b c → C a c) (hc : CoTransitive C)
    {a b c : B} (hab : RankLT C a b) (hbc : RankLT C b c) : RankLT C a c := by
  rcases hab with ⟨hab, nab⟩ | ⟨hba, hba'⟩ <;>
    rcases hbc with ⟨hbc, nbc⟩ | ⟨hcb, hcb'⟩
  · exact Or.inl ⟨hab.trans hbc, fun h => (hc hab hbc h).elim nab nbc⟩
  · rcases lt_trichotomy a c with hac | rfl | hca
    · exact Or.inl ⟨hac, fun h => nab (ht h hcb')⟩
    · exact (nab hcb').elim
    · exact Or.inr ⟨hca, (hc hca hab hcb').resolve_right nab⟩
  · rcases lt_trichotomy a c with hac | rfl | hca
    · exact Or.inl ⟨hac, fun h => nbc (ht hba' h)⟩
    · exact (nbc hba').elim
    · exact Or.inr ⟨hca, (hc hbc hca hba').resolve_left nbc⟩
  · exact Or.inr ⟨hcb.trans hba, ht hcb' hba'⟩

theorem rankLT_of_reverse {C : B → B → Prop} {a b : B} (hab : a < b) :
    RankLT C b a ↔ C a b := by
  simp [RankLT, hab, not_lt_of_gt hab]

private theorem rankLT_strictTotalOrder {C : B → B → Prop}
    (ht : ∀ ⦃a b c⦄, C a b → C b c → C a c) (hc : CoTransitive C) :
    IsStrictTotalOrder B (RankLT C) := by
  classical
  refine {
    irrefl := ?_
    trans := fun _ _ _ => rankLT_trans ht hc
    trichotomous := ?_ }
  · intro a b hab hba
    rcases lt_trichotomy a b with h | rfl | h
    · by_cases hC : C a b
      · exact (hba (Or.inr ⟨h, hC⟩)).elim
      · exact (hab (Or.inl ⟨h, hC⟩)).elim
    · rfl
    · by_cases hC : C b a
      · exact (hab (Or.inr ⟨h, hC⟩)).elim
      · exact (hba (Or.inl ⟨h, hC⟩)).elim
  · intro a h
    simp [RankLT] at h

end Closure

/-- Realize a transitive, co-transitive inversion relation by a bijective block ranking. -/
theorem exists_blockRanking {n : ℕ} {C : Fin n → Fin n → Prop}
    (ht : ∀ ⦃a b c⦄, C a b → C b c → C a c) (hc : CoTransitive C) :
    ∃ ρ : Equiv.Perm (Fin n), ∀ ⦃a b⦄, a < b → (ρ b < ρ a ↔ C a b) := by
  classical
  let r := RankLT C
  let ordered := @linearOrderOfSTO (Fin n) r (rankLT_strictTotalOrder ht hc) (Classical.decRel r)
  let e := @Fintype.orderIsoFinOfCardEq (Fin n) ordered _ n (Fintype.card_fin n)
  refine ⟨e.toEquiv.symm, fun a b hab => ?_⟩
  have h := @OrderIso.lt_iff_lt (Fin n) (Fin n) _ ordered.toPreorder e
    (e.toEquiv.symm b) (e.toEquiv.symm a)
  have hb := e.toEquiv.apply_symm_apply b
  have ha := e.toEquiv.apply_symm_apply a
  change r (e.toEquiv (e.toEquiv.symm b)) (e.toEquiv (e.toEquiv.symm a)) ↔ _ at h
  rw [hb, ha] at h
  have hr := @rankLT_of_reverse (Fin n) Fin.instLinearOrder C a b hab
  exact Iff.trans h.symm hr

end D5.S3.Combinatorics.Permutation.WachsWeakOrder.InversionClosure
