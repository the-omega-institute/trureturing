import D5.S3.Geometry.Polygons.Roldan.DefectBounds
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.Polygons.Roldan.DefectBounds

open _root_.D5.S3.Geometry.Polygons.Roldan.Defect
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false
noncomputable section

namespace TopArea

abbrev signature := Reg.Support.SingleDependentReadout.signature (ℤ) (fun _ => ℤ) (fun _ => ℤ)

def actual : Realization signature :=
  realize signature (fun _ n m => areaInTriangles (topTrapezoid n m)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (n m : ℤ), R.readout () n m = (n + m)^2 - n^2

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have impossible := h 2 1
  exact (show (0 : ℤ) ≠ 5 by decide) impossible

def family : Registration arena (type_of% (@top_area)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨top_area, rejected, rejected_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := by
    intro role
    cases role
    refine ⟨(2 : ℤ), (1 : ℤ), (2 : ℤ), ?_⟩
    change areaInTriangles (topTrapezoid 2 1) ≠ areaInTriangles (topTrapezoid 2 2)
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@top_area) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Polygons.Roldan.Defect.top_area.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Polygons.Roldan.DefectBounds.TopArea.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ n m => areaInTriangles (topTrapezoid n m))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Polygons.Roldan.DefectBounds
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","fn","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end TopArea

namespace RightAreaNonnegative

abbrev signature := Reg.Support.SingleDependentReadout.signature (Sigma (fun _ : ℤ => ℤ)) (fun _ => ℤ) (fun _ => ℤ)

def actual : Realization signature :=
  realize signature (fun _ nm w => areaInTriangles (rightAtNonnegative nm.1 nm.2 w)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (n m w : ℤ), R.readout () ⟨n, m⟩ w = 3*n^2 - m^2 - 2*(2*n-m)*w

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have impossible := h 2 1 0
  exact (show (0 : ℤ) ≠ 11 by decide) impossible

def family : Registration arena (type_of% (@right_area_nonnegative)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨right_area_nonnegative, rejected, rejected_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := by
    intro role
    cases role
    refine ⟨⟨2, 1⟩, (0 : ℤ), (1 : ℤ), ?_⟩
    change areaInTriangles (rightAtNonnegative 2 1 0) ≠ areaInTriangles (rightAtNonnegative 2 1 1)
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@right_area_nonnegative) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Polygons.Roldan.Defect.right_area_nonnegative.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Polygons.Roldan.DefectBounds.RightAreaNonnegative.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ nm w => areaInTriangles (rightAtNonnegative nm.1 nm.2 w))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Polygons.Roldan.DefectBounds
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body","body","body","fn","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RightAreaNonnegative

namespace RightAreaNegative

abbrev signature := Reg.Support.SingleDependentReadout.signature (Sigma (fun _ : ℤ => ℤ)) (fun _ => ℤ) (fun _ => ℤ)

def actual : Realization signature :=
  realize signature (fun _ nm w => areaInTriangles (rightAtNegative nm.1 nm.2 w)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (n m w : ℤ), R.readout () ⟨n, m⟩ w = 3*n^2 - m^2 - 2*(2*n-m)*w - w^2

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have impossible := h 2 1 0
  exact (show (0 : ℤ) ≠ 11 by decide) impossible

def family : Registration arena (type_of% (@right_area_negative)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨right_area_negative, rejected, rejected_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := by
    intro role
    cases role
    refine ⟨⟨2, 1⟩, (0 : ℤ), (-1 : ℤ), ?_⟩
    change areaInTriangles (rightAtNegative 2 1 0) ≠ areaInTriangles (rightAtNegative 2 1 (-1))
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@right_area_negative) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Polygons.Roldan.Defect.right_area_negative.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Polygons.Roldan.DefectBounds.RightAreaNegative.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ nm w => areaInTriangles (rightAtNegative nm.1 nm.2 w))
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Polygons.Roldan.DefectBounds
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body","body","body","fn","arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end RightAreaNegative

namespace SourceFloor

abbrev signature := Reg.Support.SingleDependentReadout.signature (Unit) (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ n => ⌊(n : ℝ) * Real.sqrt 3⌋₊) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (n : ℕ), R.readout () () n = Nat.sqrt (3*n^2)

private theorem sqrt_two : Nat.sqrt (3 * 2^2) = 3 :=
  (Nat.eq_sqrt'.2 (show 3^2 ≤ 3 * 2^2 ∧ 3 * 2^2 < (3+1)^2 by decide)).symm

private theorem sqrt_three : Nat.sqrt (3 * 3^2) = 5 :=
  (Nat.eq_sqrt'.2 (show 5^2 ≤ 3 * 3^2 ∧ 3 * 3^2 < (5+1)^2 by decide)).symm

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have impossible := h 2
  change (0 : ℕ) = Nat.sqrt (3 * 2^2) at impossible
  rw [sqrt_two] at impossible
  exact (by decide : (0 : ℕ) ≠ 3) impossible

def family : Registration arena (type_of% (@source_floor)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨source_floor, rejected, rejected_fails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := by
    intro role
    cases role
    refine ⟨(), (2 : ℕ), (3 : ℕ), ?_⟩
    change (⌊((2 : ℕ) : ℝ) * Real.sqrt 3⌋₊ : ℕ) ≠ ⌊((3 : ℕ) : ℝ) * Real.sqrt 3⌋₊
    rw [source_floor 2, source_floor 3, sqrt_two, sqrt_three]
    decide

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@source_floor) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.Polygons.Roldan.Defect.source_floor.__information_unit
  realizationName := `Reg.D5.S3.Geometry.Polygons.Roldan.DefectBounds.SourceFloor.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => ⌊(n : ℝ) * Real.sqrt 3⌋₊)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Polygons.Roldan.DefectBounds
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SourceFloor

end

end Reg.D5.S3.Geometry.Polygons.Roldan.DefectBounds
