import D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion

open _root_.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
open _root_.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.SixCellReadout
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit
open scoped ComplexOrder
noncomputable section SourceReadout

set_option autoImplicit false

private abbrev signature :=
  SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x => 0 ≤ x) (fun t => nomatch t)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => False) (fun t => nomatch t)

private abbrev arena : Arena where
  signature := signature
  Law r := ∀ x y z : ℝ,
    (∃ ρ : StateMatrix, ρ.PosSemidef ∧ ρ.trace = 1 ∧ coarseMass ρ = ![x,y,z]) ↔
      r.readout () () x ∧ 0 ≤ y ∧ 0 ≤ z ∧ x+y+z=1 ∧ z^2 ≤ 4*x*y

private theorem erased_fails : ¬ arena.Law erased := by
  intro wrong
  have existsState := (coarse_region_iff 1 0 0).mpr (by norm_num)
  exact ((wrong 1 0 0).mp existsState).1

private theorem separate_readings : (0 ≤ (1 : ℝ)) ≠ (0 ≤ (-1 : ℝ)) := by
  intro same
  have possible : (0 : ℝ) ≤ 1 := zero_le_one
  rw [same] at possible
  norm_num at possible

def coarseSource : Registration arena (type_of% (@coarse_region_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨coarse_region_iff, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased erased_fails
  dependence := by
    rintro ⟨⟩
    exact ⟨(), 1, -1, separate_readings⟩

def coarseAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@coarse_region_iff) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion.coarse_region_iff.audit
  realizationName :=
    `Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion.coarseSource
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨coarseSource⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => 0 ≤ x) (fun t => nomatch t))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end SourceReadout

end Reg.D5.S3.Geometry.UnitQuaternions.ConeAddressBranchedCover.CoarseMassRegion
