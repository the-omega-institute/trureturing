import D5.S3.Geometry.Lorentz.Cosmology.DynamicalScalarGate
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import Mathlib.Tactic.NormNum

/-! The leading Hubble response depends on the coupling setting. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.DynamicalScalarGate
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.Cosmology.DynamicalScalarGate

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Setting) (fun _ => ℚ)

private def actual : Realization signature :=
  realize signature (fun _ _ s => -(s.sign ^ 2) / 28) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def law (M : Realization signature) : Prop :=
  ∀ s : Setting,
    let response := M.readout () () s
    Solves s (coefficients s) ∧
    ∀ (u reference : ℕ → State), Solves s u → Solves .off reference →
      (∀ j : Fin 4, (u j).pointer = 0) ∧
      (u 4).pointer = s.sign / 12 ∧
      (∀ j : Fin 7, (u j).hubble = (reference j).hubble) ∧
      (u 7).hubble - (reference 7).hubble = response

private abbrev arena : Arena := ⟨signature, law⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro bad
  have plus := scalar_gate_leading_coefficients .plus
  have off := scalar_gate_leading_coefficients .off
  have hreal := (plus.2 (coefficients .plus) (coefficients .off) plus.1 off.1).2.2.2
  have hzero := ((bad .plus).2 (coefficients .plus) (coefficients .off) plus.1 off.1).2.2.2
  change (coefficients .plus 7).hubble - (coefficients .off 7).hubble = 0 at hzero
  rw [hzero] at hreal
  norm_num [Setting.sign] at hreal

def source : Registration arena (type_of% @scalar_gate_leading_coefficients) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@scalar_gate_leading_coefficients, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    refine ⟨(), .off, .plus, ?_⟩
    change -(Setting.off.sign ^ 2) / 28 ≠ -(Setting.plus.sign ^ 2) / 28
    norm_num [Setting.sign]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@scalar_gate_leading_coefficients) (Realization signature) Unit Unit where
  unitName := `DynamicalScalarGate.scalar_gate_leading_coefficients.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.Cosmology.DynamicalScalarGate.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => -(s.sign ^ 2) / 28) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.Cosmology.DynamicalScalarGate
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.Cosmology.DynamicalScalarGate
