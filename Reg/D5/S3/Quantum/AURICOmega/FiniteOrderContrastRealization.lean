import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Quantum.AURICOmega.FiniteOrderContrastRealization
import Mathlib.Algebra.Module.ULift

/-! The absolute coefficient in the unit branch of the exact sixth-power realization theorem. -/

namespace Reg.D5.S3.Quantum.AURICOmega.FiniteOrderContrastRealization

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.AURICOmega.FiniteOrderContrastRealization (SixthPowerRealizable sixth_power_realizable_iff)
open LeanInformationAudit Module

set_option autoImplicit false

noncomputable section

universe u

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℚ) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ d => |d|) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ d => |d| + 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {E : Type u} [AddCommGroup E] [Module ℂ E] (d : ℚ),
    SixthPowerRealizable E d ↔ Nontrivial E ∧
      (R.readout () () d = 1 ∨ |d| = 1 / 2 ∨ |d| = 2)

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  intro h
  let E := ULift.{u} ℂ
  have he : SixthPowerRealizable E 1 :=
    (sixth_power_realizable_iff (E := E) 1).2 ⟨inferInstance, Or.inl (by norm_num)⟩
  have hfalse := ((h (E := E) 1).1 he).2
  change |(1 : ℚ)| + 1 = 1 ∨ |(1 : ℚ)| = 1 / 2 ∨ |(1 : ℚ)| = 2 at hfalse
  norm_num at hfalse

def family :
    Registration arena.{u} (type_of% @sixth_power_realizable_iff.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@sixth_power_realizable_iff.{u}, rejected, rejected_law⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.{u}.Law actual rejected rejected_law
  dependence := fun _ => ⟨(), 0, 1, by change |(0 : ℚ)| ≠ |(1 : ℚ)|; norm_num⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sixth_power_realizable_iff.{u}) (Realization signature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.FiniteOrderContrastRealization.unit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.FiniteOrderContrastRealization.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ d => |d|) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.FiniteOrderContrastRealization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.AURICOmega.FiniteOrderContrastRealization
