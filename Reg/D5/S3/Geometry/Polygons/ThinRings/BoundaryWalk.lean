import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.Polygons.ThinRings.BoundaryWalk
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.Polygons.ThinRings.BoundaryWalk

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.MehrdadThinRing

noncomputable section


-- Source readout for MehrdadZonotopeRows.hull_interior_nonempty.
namespace Interior

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Set (ℝ × ℝ)) (fun _ => Set (ℝ × ℝ))

def readout (_ : Unit) (_ : Unit) (K : Set (ℝ × ℝ)) : Set (ℝ × ℝ) := interior K

def actual : Realization signature :=
  realize signature readout (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ}, 1 ≤ n → (R.readout () () (hull n)).Nonempty

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  exact Set.not_nonempty_empty (law (n := 1) (by decide))

def binding : Registration arena (type_of% @_root_.MehrdadZonotopeRows.hull_interior_nonempty) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.MehrdadZonotopeRows.hull_interior_nonempty, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law
    actual rejected rejected_law
  dependence := by
    intro role
    refine ⟨(), ∅, Set.univ, ?_⟩
    change interior (∅ : Set (ℝ × ℝ)) ≠ interior Set.univ
    rw [interior_empty, interior_univ]
    intro h
    have hm : ((0, 0) : ℝ × ℝ) ∈ (∅ : Set (ℝ × ℝ)) :=
      h.symm ▸ Set.mem_univ _
    exact hm

def registration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@_root_.MehrdadZonotopeRows.hull_interior_nonempty) (Realization signature) Unit Unit := {
  unitName := `MehrdadZonotopeRows.hull_interior_nonempty.«Reg.D5.S3.Geometry.Polygons.ThinRings.BoundaryWalk/Reg.D5.S3.Geometry.Polygons.ThinRings.BoundaryWalk.Interior.arena/[anonymous]».__information_unit
  realizationName := `Reg.D5.S3.Geometry.Polygons.ThinRings.BoundaryWalk.Interior.binding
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
    owner := `D5.S3.Geometry.Polygons.ThinRings.BoundaryWalk
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false}]}
  continuation := .unknown
  familyRecord := none
  options := #[]}

end Interior

end
end Reg.D5.S3.Geometry.Polygons.ThinRings.BoundaryWalk
