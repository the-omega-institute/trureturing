import D5.S3.Geometry.Lorentz.OrbitalShearTransfer
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Tactic.NormNum
import Reg.Support.UniverseSingleReadout

/-! Source registration for the axial transfer in the shear constraint. -/

open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open D5.S3.Geometry.Lorentz.OrbitalShearTransfer
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Geometry.Lorentz.OrbitalShearTransfer

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ charge => charge) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def shearLaw (R : Realization signature) : Prop :=
  ∀ (momentumSq axial shear : ℝ),
    (∃ transverse : ℝ, transverse * transverse + axial * axial = momentumSq ∧
      transverse * axial = shear) ↔
    (axial * axial ≤ momentumSq ∧
      shear * shear = axial * R.readout () () axial * (momentumSq - axial * axial))

private abbrev arena : Arena := ⟨signature, shearLaw⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have contrast := ((law 25 4 12).mp ⟨3, by norm_num, by norm_num⟩).2
  have zeroReadout : erased.readout () () (4 : ℝ) = 0 := rfl
  rw [zeroReadout] at contrast
  norm_num at contrast

def source : Registration arena (type_of% orbital_shear_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨orbital_shear_iff, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual erased erased_fails
  dependence := by
    intro _
    exact ⟨(), 0, 1, zero_ne_one⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    orbital_shear_iff (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.Lorentz.OrbitalShearTransfer.orbital_shear_iff.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Lorentz.OrbitalShearTransfer.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ charge => charge) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Lorentz.OrbitalShearTransfer
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.Lorentz.OrbitalShearTransfer
