import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.Polygons.ThinRings.ZonotopeRows
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.Polygons.ThinRings.ZonotopeRows

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.MehrdadThinRing

noncomputable section

private theorem hull_zero : hull 0 = {(0, 0)} := by
  have h : directions 0 = ∅ := by decide
  simp [hull, h, embed]


-- Source readout for MehrdadZonotopeRows.hull_swap.
namespace Swap

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ × ℝ)

def readout (_ : Unit) (x y : ℝ) : ℝ × ℝ := (y, x)

def actual : Realization signature :=
  realize signature readout (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => (1, 0)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} {x y : ℝ}, R.readout () x y ∈ hull n ↔ (x, y) ∈ hull n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have hp := (law (n := 0) (x := 0) (y := 0)).mpr (by simp [hull_zero])
  change ((1, 0) : ℝ × ℝ) ∈ hull 0 at hp
  simp [hull_zero] at hp

def binding : Registration arena (type_of% @_root_.MehrdadZonotopeRows.hull_swap) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.MehrdadZonotopeRows.hull_swap, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual rejected rejected_law
  dependence := by
    intro role
    refine ⟨0, 0, 1, ?_⟩
    intro h
    have hx := congrArg Prod.fst
      (show ((0, 0) : ℝ × ℝ) = ((1, 0) : ℝ × ℝ) from h)
    norm_num at hx

def registration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.MehrdadZonotopeRows.hull_swap) (Realization signature) Unit Unit := {
  unitName := `MehrdadZonotopeRows.hull_swap.«Reg.D5.S3.Geometry.Polygons.ThinRings.ZonotopeRows/Reg.D5.S3.Geometry.Polygons.ThinRings.ZonotopeRows.Swap.arena/[anonymous]».__information_unit
  realizationName := `Reg.D5.S3.Geometry.Polygons.ThinRings.ZonotopeRows.Swap.binding
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨binding⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature readout (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.Polygons.ThinRings.ZonotopeRows
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[]}

end Swap

end
end Reg.D5.S3.Geometry.Polygons.ThinRings.ZonotopeRows
