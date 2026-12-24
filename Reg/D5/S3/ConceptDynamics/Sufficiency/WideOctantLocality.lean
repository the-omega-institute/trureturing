import D5.S3.ConceptDynamics.Sufficiency.WideOctantLocality
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! Source-bound local sensing and canonical update observations for arbitrary widths. -/

namespace Reg.D5.S3.ConceptDynamics.Sufficiency.WideOctantLocality

open _root_.D5.S3.ConceptDynamics.Sufficiency.WideOctantLocality
open _root_.D5.S3.ConceptDynamics.Sufficiency.NonlinearOctantLocality (Local)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

namespace Radius

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun _ => ℕ) (fun w => Voxel w → Set (Voxel w))

def actual : Realization signature :=
  realize signature (fun _ w r => sensing (w := w) r) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ w _ => sensing (w := w) (radius w)) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {w : ℕ}, 0 < w → ∀ r : ℕ,
    (∃ T : State w → State w, Local (R.readout () w r) T ∧ Commutes T) ↔ radius w ≤ r

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have he := (radius_iff (w := 1) (by decide) (radius 1)).mpr le_rfl
  have he' := (h (w := 1) (by decide) 0).mp he
  exact (by decide : ¬ radius 1 ≤ 0) he'

def family : Registration arena (type_of% @radius_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@radius_iff, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := by
    intro i
    refine ⟨1, 0, 1, ?_⟩
    intro h
    let p : Voxel 1 := fun _ => 0
    let q : Voxel 1 := fun k => if k = 0 then 1 else 0
    have he : sensing 0 p = sensing 1 p := congrFun h p
    have h1 : q ∈ sensing 1 p := by
      change dist p q ≤ 1
      decide
    have h0 : q ∉ sensing 0 p := by
      change ¬ dist p q ≤ 0
      decide
    exact h0 (he ▸ h1)

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@radius_iff) (Realization signature) Unit Unit where
  unitName := `D5.S3.ConceptDynamics.Sufficiency.WideOctantLocality.radius_iff.__information_unit
  realizationName := `Reg.D5.S3.ConceptDynamics.Sufficiency.WideOctantLocality.Radius.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ w r => sensing (w := w) r) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Sufficiency.WideOctantLocality
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Radius

end
end Reg.D5.S3.ConceptDynamics.Sufficiency.WideOctantLocality
