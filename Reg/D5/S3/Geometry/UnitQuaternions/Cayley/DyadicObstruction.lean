import D5.S3.Geometry.UnitQuaternions.Cayley.DyadicObstruction
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source-bound audits for the dyadic scalar reads. -/

open scoped Quaternion
open _root_.D5.S3.Geometry.UnitQuaternions.Cayley
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Module
open Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false

namespace Reg.D5.S3.Geometry.UnitQuaternions.Cayley.DyadicObstruction

namespace Coordinates

private abbrev sig := signature Unit (fun _ => Dyadic) (fun _ => ℚ)

private def actual : Realization sig :=
  realize sig (fun _ _ x => x.toRat) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1/2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law R := ∀ (x y z : Dyadic) (m : ℤ)
    (_h : x.toRat^2+y.toRat^2+z.toRat^2 = m),
      ∃ a b c : ℤ, R.readout () () x = a ∧ y.toRat = b ∧ z.toRat = c

private theorem bad : ¬ arena.Law rejected := by
  intro h
  obtain ⟨a, _, _, ha, _, _⟩ := h 0 0 0 0 (by norm_num)
  change (1/2 : ℚ) = a at ha
  have hA : (2 : ℤ)*a = 1 := by
    exact_mod_cast (show (2 : ℚ)*(a : ℚ) = 1 by linarith)
  omega

def source : Registration arena (type_of% @integral_of_sum_three_sq_eq_int) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨integral_of_sum_three_sq_eq_int, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    exact ⟨(), 0, 1, by change (0 : ℚ) ≠ 1; norm_num⟩

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@integral_of_sum_three_sq_eq_int) (Realization sig) Unit Unit where
  unitName := .str ``integral_of_sum_three_sq_eq_int "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => x.toRat) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.Cayley.DyadicObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "arg", "body",
        "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Coordinates

namespace Radius

private abbrev sig := signature Unit (fun _ => ℚ) (fun _ => ℚ)

private def actual : Realization sig :=
  realize sig (fun _ _ x => x) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law T := ∀ R : ℚ,
    (∃ a b c x y z : Dyadic,
      a.toRat^2+b.toRat^2+c.toRat^2 ≤ R ∧
      x.toRat^2+y.toRat^2+z.toRat^2 ≤ R ∧
      chart a.toRat b.toRat c.toRat =
        chart x.toRat y.toRat z.toRat * (⟨0,0,0,-1⟩ : ℍ[ℚ])) ↔
      1 ≤ T.readout () () R

private theorem bad : ¬ arena.Law rejected := by
  intro h
  have hf := (dyadic_chart_quarter_turn_iff 0).mp ((h 0).mpr (by change (1 : ℚ) ≤ 1; rfl))
  norm_num at hf

def source : Registration arena (type_of% @dyadic_chart_quarter_turn_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨dyadic_chart_quarter_turn_iff, rejected, bad⟩
  sensitivity := sensitivity arena.Law actual rejected bad
  dependence := by
    intro _
    exact ⟨(), 0, 1, by change (0 : ℚ) ≠ 1; norm_num⟩

def registration : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@dyadic_chart_quarter_turn_iff) (Realization sig) Unit Unit where
  unitName := .str ``dyadic_chart_quarter_turn_iff "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.Cayley.DyadicObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Radius

end Reg.D5.S3.Geometry.UnitQuaternions.Cayley.DyadicObstruction
