import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Geometry.UnitQuaternions.PellSharpDiagonal

/-! The Pell witnesses attain the signed diagonal reading at arbitrarily large
least denominators. Erasing the reading makes the scaled equality impossible. -/

namespace Reg.D5.S3.Geometry.UnitQuaternions.PellSharpDiagonal

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Geometry.UnitQuaternions.PellSharpDiagonal
open scoped Quaternion

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℍ[ℚ]) (fun _ => ℚ)

def actual : Realization signature :=
  realize signature (fun _ _ q => diagonalReading q) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ bound : ℕ, ∃ H x y z : ℤ, (bound : ℤ) < H ∧
    2 * (x + y + z)^2 - 3 * H^2 = -1 ∧
    Quaternion.normSq (pureRotor H x y z) = 1 ∧
    (H : ℚ)^2 * R.readout () () (pureRotor H x y z) = -1 ∧
    Clears H (pureRotor H x y z) ∧
    ∀ k : ℤ, Clears k (pureRotor H x y z) → H ∣ k

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨H, x, y, z, _, _, _, reading, _, _⟩ := law 0
  norm_num [erased, realize] at reading

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), pureRotor 1 1 0 0, pureRotor 89 81 (-8) 36, ?_⟩
  norm_num [actual, realize, diagonalReading, pureRotor]

def evidence : Registration arena (type_of% (@unbounded_pell_rotors)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨unbounded_pell_rotors, erased, erased_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unbounded_pell_rotors) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.PellSharpDiagonal.unbounded_pell_rotors.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.PellSharpDiagonal.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ q => diagonalReading q) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PellSharpDiagonal
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "body", "arg", "body", "arg", "body", "arg", "body",
        "arg", "arg", "arg", "fn", "arg", "fn", "arg", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.UnitQuaternions.PellSharpDiagonal
