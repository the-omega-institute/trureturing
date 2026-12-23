import D5.S3.Quantum.AURICOmega.SheetBeat.PellTerminalCompatibility
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellTerminalCompatibility

open _root_.D5.S3.Quantum.AURICOmega.Klein64TwoSheetPurity (Mat)
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.Klein64NineMatrixSquare
open _root_.D5.S3.Quantum.AURICOmega.SheetBeat.PellTerminalCompatibility
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped Matrix

set_option autoImplicit false
noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature
    (Σ _ : List (Fin 64), ℚ) (fun _ => Mat) (fun _ => Mat)

private def transported (gs : List (Fin 64)) (c : ℚ) (Y : Mat) : Mat :=
  let Γ := gateProduct gs
  Γᵀ * frameDephase c 0 (Γ * Y * Γᵀ) * Γ

private def actual : Realization signature :=
  realize signature (fun _ p Y => transported p.1 p.2 Y) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ gs : List (Fin 64),
    let Q := square 2 2
    let Γ := gateProduct gs
    (Γᵀ * Q * Γ = Q ∨ Γᵀ * Q * Γ = -Q) →
      ∃ r : Fin 3, (r = 0 ∨ r = 1) ∧ ∀ (c : ℚ) (Y : Mat),
        R.readout () ⟨gs, c⟩ Y = frameDephase c r Y

private theorem erasedFails : ¬ arena.Law erased := by
  intro h
  have hEmpty : (gateProduct [])ᵀ * square 2 2 * gateProduct [] = square 2 2 := by
    simp [gateProduct]
  obtain ⟨r, _, readoutEq⟩ := h [] (Or.inl hEmpty)
  have bad : (0 : Mat) = frameDephase 1 r 1 := readoutEq 1 1
  rw [frameDephase_eq, sub_self, zero_smul, add_zero, one_smul] at bad
  exact (by decide +kernel : (0 : Mat) ≠ 1) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨[], 1⟩, 0, 1, ?_⟩
  change transported [] 1 0 ≠ transported [] 1 1
  simp [transported, gateProduct, frameDephase_eq]

/-- Register the transported laboratory pinch under the signed center-axis condition. -/
def source : Registration arena (type_of% @pellTerminalCompatibleRow_of_centerAxis) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨pellTerminalCompatibleRow_of_centerAxis, erased, erasedFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erasedFails
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pellTerminalCompatibleRow_of_centerAxis) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.AURICOmega.SheetBeat.PellTerminalCompatibility.pellTerminalCompatibleRow_of_centerAxis.__information_unit
  realizationName :=
    `Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellTerminalCompatibility.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p Y =>
    let Γ := gateProduct p.1
    Γᵀ * frameDephase p.2 0 (Γ * Y * Γᵀ) * Γ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.SheetBeat.PellTerminalCompatibility
    definition := none
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "body", "fn", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.AURICOmega.SheetBeat.PellTerminalCompatibility
