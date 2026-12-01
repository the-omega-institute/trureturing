import D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! A source-bound audit of the two `B` factors in the ordered-triple count. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum

open _root_.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℕ
    (fun n => Finset (Fin n → ZMod 3))
    (fun n => Finset ((Fin n → ZMod 3) × (Fin n → ZMod 3)))

def actual : Realization signature :=
  realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e)

def emptyB : Realization signature :=
  realize signature (fun _ n _ => (∅ : Finset (Fin n → ZMod 3)) ×ˢ ∅) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {n s t : ℕ}, 3 ≤ n → (s = 4 ∨ s = 5) → t < 3 ^ n →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = s ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (s * (t - t % 9) + (t % 9) ^ 2 -
        (9 - s) * max 0 (max (t % 9 - 3) (2 * (t % 9) - 9)))

theorem emptyB_fails : ¬ arena.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ :=
    (h (n := 3) (s := 4) (t := 1) (by decide) (Or.inl rfl) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 3 → ZMod 3)) ×ˢ ∅)).filter
    fun p => p.1 + p.2.1 = p.2.2).card = 1 at hcount
  simp at hcount

theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨3, {0}, ∅, ?_⟩
  change ({0} : Finset (Fin 3 → ZMod 3)) ×ˢ {0} ≠
    (∅ : Finset (Fin 3 → ZMod 3)) ×ˢ ∅
  simp

def family : Registration arena (type_of% (@result)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result, emptyB, emptyB_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual emptyB
    emptyB_fails
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.result.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def arenaSix : Arena where
  signature := signature
  Law R := ∀ {n t : ℕ}, 2 ≤ n → t < 3 ^ n →
    IsGreatest
      {k : ℕ | ∃ A B : Finset (Fin n → ZMod 3), A.card = 6 ∧ B.card = t ∧
        ((A ×ˢ R.readout () n B).filter fun p => p.1 + p.2.1 = p.2.2).card = k}
      (6 * (t - t % 9) + (t % 9) ^ 2 -
        3 * max 0 (max (t % 9 - 3) (2 * (t % 9) - 9)))

theorem emptyB_fails_six : ¬ arenaSix.Law emptyB := by
  intro h
  obtain ⟨A, B, _, _, hcount⟩ :=
    (h (n := 2) (t := 1) (by decide) (by decide)).1
  change ((A ×ˢ ((∅ : Finset (Fin 2 → ZMod 3)) ×ˢ ∅)).filter
    fun p => p.1 + p.2.1 = p.2.2).card = 1 at hcount
  simp at hcount

def familySix : Registration arenaSix (type_of% (@result_six)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result_six, emptyB, emptyB_fails_six⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arenaSix.Law actual emptyB
    emptyB_fails_six
  dependence := dependence

def auditSix : LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@result_six) (Realization signature) Unit Unit where
  unitName := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.result_six.__information_unit
  realizationName := `Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.familySix
  realizationSource := none
  generated := false
  arena := .source ⟨arenaSix⟩
  objectArena := .source ⟨arenaSix⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arenaSix ⟨familySix⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ B => B ×ˢ B) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body",
        "fn", "arg", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "fn", "arg", "arg", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum
