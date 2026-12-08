import D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64SharpRetention
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64SharpRetention

open _root_.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64SharpRetention
open _root_.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64PayloadGramImage
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℚ (fun _ => ℚ) (fun _ => Prop)

private def actual : Realization signature :=
  realize signature (fun _ m₀ m => PurePreparable 2 ((25*m₀/33)/m) (8/33)) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ (m₀ m : ℚ), 0 < m₀ → m₀ ≤ 1 → 0 < m → m ≤ 1 →
    ((r.readout () m₀ m ∧ PurePreparable 2 ((3*m₀/5)/m) 0) ↔ m = m₀)

private theorem erased_fails : ¬ arena.Law erased := by
  intro h
  exact ((h 1 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr rfl).1

private theorem observation_changes :
    PurePreparable 2 ((25*(1:ℚ)/33)/1) (8/33) ≠
      PurePreparable 2 ((25*(1:ℚ)/33)/(1/2)) (8/33) := by
  have attainable := ((two_outputs_identify 1 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr rfl).1
  have unattainable : ¬ PurePreparable 2 ((25*(1:ℚ)/33)/(1/2)) (8/33) := by
    intro h
    obtain ⟨k, equality⟩ := (pure_image_classification.2.2.1 _ _).mp h
    unfold deficit at equality
    norm_num at equality
    nlinarith only [equality, sq_nonneg k]
  intro eq
  exact unattainable (eq ▸ attainable)

def source : Registration arena (type_of% @two_outputs_identify) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨two_outputs_identify, erased, erased_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    rintro ⟨⟩
    exact ⟨1, 1, 1/2, observation_changes⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@two_outputs_identify) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64SharpRetention.two_outputs_identify.audit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64SharpRetention.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ m₀ m => PurePreparable 2 ((25*m₀/33)/m) (8/33)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64SharpRetention
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Quantum.AURICOmega.RationalPreparation.Klein64SharpRetention
