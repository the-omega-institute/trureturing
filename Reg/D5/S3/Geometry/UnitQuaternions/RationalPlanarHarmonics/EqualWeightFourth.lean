import D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.EqualWeightFourth
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.EqualWeightFourth

open _root_.D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support
open LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev Coordinates := (Fin 64 → ℚ) × (Fin 64 → ℚ)

private abbrev signature := SingleDependentReadout.signature Unit
  (fun _ => Coordinates) (fun _ => ℂ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ _ xy => fourthSignal xy.1 xy.2) (fun e => nomatch e)

private def erased : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ (x y : Fin 64 → ℚ), (∀ i, x i^2+y i^2=1) →
    r.readout () () (x,y) ≠ 0

private theorem rejects_erasure : ¬ arena.Law erased := by
  intro claim
  have failed := claim (fun _ => 1) (fun _ => 0) (by intro i; norm_num)
  exact failed rfl

private theorem different_totals :
    fourthSignal (fun _ => 1) (fun _ => 0) ≠
      fourthSignal (fun _ => 3/5) (fun _ => 4/5) := by
  intro same
  have equal := congrArg Complex.re same
  norm_num [fourthSignal, Finset.sum_const, Fintype.card_fin, nsmul_eq_mul, pow_succ,
    Complex.mul_re, Complex.mul_im] at equal

noncomputable def source : Registration arena (type_of% (@equal_weight_fourth)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨equal_weight_fourth, erased, rejects_erasure⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased rejects_erasure
  dependence := by
    rintro ⟨⟩
    exact ⟨(), (fun _ => 1, fun _ => 0), (fun _ => 3/5, fun _ => 4/5), different_totals⟩

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@equal_weight_fourth) (Realization signature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.EqualWeightFourth.equal_weight_fourth.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.EqualWeightFourth.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ xy => fourthSignal xy.1 xy.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.EqualWeightFourth
    definition := none
    coordinates := #[0,1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.RationalPlanarHarmonics.EqualWeightFourth
