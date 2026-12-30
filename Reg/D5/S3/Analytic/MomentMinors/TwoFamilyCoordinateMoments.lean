import D5.S3.Analytic.MomentMinors.TwoFamilyCoordinateMoments
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Exact-source registration for weighted two-family recovery. -/

namespace Reg.D5.S3.Analytic.MomentMinors.TwoFamilyCoordinateMoments

open _root_.D5.S3.Analytic.MomentMinors.TwoFamilyCoordinateMoments
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u

private abbrev sig := signature (Type u) id id

private def actual : Realization sig.{u} :=
  realize sig (fun _ _ i => i) (fun e => nomatch e)

private def erased : Realization sig.{u} :=
  realize sig (fun _ _ i => Classical.choice ⟨i⟩) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{u}
  Law R := ∀ {I : Type u} (i j : I) (P Q : Family I),
    P.weightLeft ≠ 0 → P.weightRight ≠ 0 → P.minor i j ≠ 0 →
    SameReadout (R.readout () I i) j P Q → P = Q ∨ P = Q.swap

private theorem bad : ¬ arena.{u}.Law erased.{u} := by
  classical
  intro h
  let I := ULift.{u} Bool
  let j : I := Classical.choice ⟨⟨false⟩⟩
  let i : I := ⟨!j.down⟩
  have hij : i ≠ j := by
    intro he
    have he' := congrArg ULift.down he
    cases j.down <;> simp [i] at he'
  have herase : erased.{u}.readout () I i = j := rfl
  let a (k : I) : ℝ := if k = j then 0 else 1
  let b (k : I) : ℝ := if k = j then 1 else 0
  have hai : a i = 1 := ite_eq_right hij
  have hbi : b i = 0 := ite_eq_right hij
  have haj : a j = 0 := ite_eq_left rfl
  have hbj : b j = 1 := ite_eq_left rfl
  let P : Family I := ⟨a, b, 1, 1⟩
  let Q : Family I := ⟨fun k => -a k, b, 1, 1⟩
  have hm : P.minor i j ≠ 0 := by norm_num [Family.minor, P, hai, hbi, haj, hbj]
  have he : SameReadout j j P Q := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k
      simp [Family.axis, P, Q]
    · intro k
      simp [Family.pair, P, Q, haj]
    · intro k
      simp [Family.pair, P, Q, haj]
    · simp [Family.axis, P, Q, haj]
    · simp [Family.axis, P, Q, haj]
    · simp [Family.pair, P, Q, haj]
    · simp [Family.pair, P, Q, haj]
  rw [← herase] at he
  rcases h i j P Q (by norm_num [P]) (by norm_num [P]) hm he with hh | hh
  · have e := congrArg (fun F : Family I => F.left i) hh
    norm_num [P, Q, hai] at e
  · have e := congrArg (fun F : Family I => F.left i) hh
    norm_num [P, Q, Family.swap, hai, hbi] at e

def source : Registration arena.{u} (type_of% @recover.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@recover.{u}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := by
    intro _
    refine ⟨ULift.{u} Bool, ⟨false⟩, ⟨true⟩, ?_⟩
    change (ULift.up false : ULift.{u} Bool) ≠ ULift.up true
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@recover.{u}) (Realization sig.{u}) Unit Unit where
  unitName := .str ``recover "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨source.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ i => i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.MomentMinors.TwoFamilyCoordinateMoments
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "fn", "fn", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Analytic.MomentMinors.TwoFamilyCoordinateMoments
