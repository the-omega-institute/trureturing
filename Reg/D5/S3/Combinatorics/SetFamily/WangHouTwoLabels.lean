import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.SetFamily.WangHouTwoLabels
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Combinatorics.SetFamily.WangHouTwoLabels

open _root_.D5.S3.Combinatorics.SetFamily.WangHouTwoLabels
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

abbrev signature : Signature where
  Params := Unit
  State _ := Finset (Multiset (Fin 2))
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ A => A.card) (fun a => nomatch a)

private def constant (c : ℕ) : Realization signature :=
  realize signature (fun _ _ _ => c) (fun a => nomatch a)

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  exact ⟨(), ∅, {(0 : Multiset (Fin 2))}, by simp [actual, realize]⟩

namespace Bound

/-- Observe the first family's cardinality in the upper bound. The equality characterization
and all original hypotheses are retained. -/
abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k t : ℕ} (_htk : t ≤ k) {A B : Finset (Multiset (Fin 2))},
    IsKFamily k A → IsKFamily k B → CrossIntersects t A B →
    R.readout () () A * B.card ≤ (k - t + 1) ^ 2 ∧
      (A.card * B.card = (k - t + 1) ^ 2 ↔
        ∃ lo : ℕ, lo + (k - t) ≤ k ∧ A = intervalFamily k lo (lo + (k - t)) ∧
          B = intervalFamily k lo (lo + (k - t)))

private theorem rejected : ¬ arena.Law (constant 2) := by
  intro law
  let S : Finset (Multiset (Fin 2)) := {0}
  have hK : IsKFamily 0 S := by simp [S, IsKFamily]
  have hCross : CrossIntersects 0 S S := by simp [CrossIntersects]
  have h := (law (k := 0) (t := 0) (by decide) (A := S) (B := S) hK hK hCross).1
  simp [constant, realize, S] at h

def evidence : Registration arena (type_of% @card_product_le_and_eq_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_product_le_and_eq_iff, constant 2, rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨constant 2, ?_, rfl, rejected⟩
      intro j hj
      exact False.elim (hj (Subsingleton.elim _ _))
    · intro a
      exact nomatch a
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@card_product_le_and_eq_iff) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.SetFamily.WangHouTwoLabels.Bound.unit
  realizationName := `Reg.D5.S3.Combinatorics.SetFamily.WangHouTwoLabels.Bound.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => A.card) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamily.WangHouTwoLabels
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Bound

namespace Greatest

/-- Observe the first cardinality in the set of attainable products. -/
abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k t : ℕ}, t ≤ k →
    IsGreatest
      {p : ℕ | ∃ A B : Finset (Multiset (Fin 2)),
        IsKFamily k A ∧ IsKFamily k B ∧ CrossIntersects t A B ∧
          p = R.readout () () A * B.card}
      ((k - t + 1) ^ 2)

private theorem rejected : ¬ arena.Law (constant 0) := by
  intro law
  obtain ⟨A, B, _, _, _, h⟩ := (law (k := 0) (t := 0) (by decide)).1
  simp [constant, realize] at h

def evidence : Registration arena (type_of% @isGreatest_card_product) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@isGreatest_card_product, constant 0, rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨constant 0, ?_, rfl, rejected⟩
      intro j hj
      exact False.elim (hj (Subsingleton.elim _ _))
    · intro a
      exact nomatch a
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@isGreatest_card_product) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.SetFamily.WangHouTwoLabels.Greatest.unit
  realizationName := `Reg.D5.S3.Combinatorics.SetFamily.WangHouTwoLabels.Greatest.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ A => A.card) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.SetFamily.WangHouTwoLabels
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body",
        "arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Greatest

end
end Reg.D5.S3.Combinatorics.SetFamily.WangHouTwoLabels
