import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Combinatorics.Compositions.PrellbergFourPartClassifier

/-! The complete residual path as a source-bound observation of the lattice size. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Compositions.PrellbergFourPartClassifier

open _root_.D5.S3.Combinatorics.Compositions.PrellbergFourPartClassifier
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℤ)
    (fun _ => Cut → Fin 4 → Cut)

def actual : Realization signature :=
  realize signature (fun _ _ L => select L) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ _ _ => ⟨0, 0, 0⟩) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ {L : ℤ} {p : Cut}, 8 ≤ L → L % 4 = 0 → Residual L p →
    Good (Residual L) (r.readout () () L) p

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hp : Residual 8 ⟨0, 1, 2⟩ := by norm_num [Residual, _root_.D5.S3.Combinatorics.Compositions.PrellbergFourPartClassifier.Lattice]
  obtain ⟨⟨j, hj⟩, _⟩ := h (L := 8) (p := ⟨0, 1, 2⟩) (by decide) (by decide) hp
  change (⟨0, 0, 0⟩ : Cut) = ⟨0, 1, 2⟩ at hj
  contradiction

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 8, 12, ?_⟩
  change select 8 ≠ select 12
  intro h
  have he := congrFun (congrFun h (⟨0, 5, 8⟩ : Cut)) 0
  revert he
  decide +kernel

def sourceRegistration : Registration arena (type_of% @select_good) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@select_good, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected
    rejected_law
  dependence := dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@select_good) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Compositions.PrellbergFourPartClassifier.select_good.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Compositions.PrellbergFourPartClassifier.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ L => select L) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Compositions.PrellbergFourPartClassifier
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Compositions.PrellbergFourPartClassifier
