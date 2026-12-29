import D5.S3.Observer.Separation.BooleanBlockWithheldSchedule.Completion
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.Observer.Separation.BooleanBlockWithheldSchedule.Completion

open _root_.D5.S3.Observer.Separation.BooleanBlockWithheldSchedule.Completion
open _root_.D5.S3.Observer.Separation.BooleanBlockRowRadius
open _root_.D5.S3.Observer.Separation.BooleanBlockTeacher (Nearest)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u v w

namespace NearestCompletion

open _root_.D5.S3.Observer.Separation.BooleanBlockWithheldSchedule.Completion.Model

private abbrev sig := signature (Type v) (fun J => J → Bool) (fun J => J → Bool)
private def actual : Realization sig.{v} := realize sig (fun _ _ z => z) (fun e => nomatch e)
private def erased : Realization sig.{v} := realize sig (fun _ _ _ _ => true) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{v}
  Law R := ∀ {I : Type u} {J : Type v} {X : I → Type w}
    [Fintype I] [DecidableEq I] [Fintype J] [∀ i, Fintype (X i)]
    (d : Model I X J) (v : J → Bool) (_ : v ≠ d.label)
    (_ : ∀ i, Even (Fintype.card (X i))) (r : Tables I X J)
    (_ : r.predict = (d.target v).predict),
    rowDistance d.start (d.target (R.readout () J v)) ≤ rowDistance d.start r ∧
    (rowDistance d.start r ≤ rowDistance d.start (d.target v) → r = d.target v)

private theorem bad : ¬ arena.{u,v,w}.Law erased.{v} := by
  intro h
  let I := ULift.{u} Unit
  let J := ULift.{v} (Fin 2)
  let X : I → Type w := fun _ => ULift.{w} (Fin 4)
  let d := Model.ofSizes (I := I) (J := J) (X := X) (by intro i; simp [X])
  have he (i : I) : Even (Fintype.card (X i)) := by simpa [X] using (show Even (4 : ℕ) from ⟨2, rfl⟩)
  have hn : (fun _ : J => false) ≠ d.label := by
    intro h
    simpa [label, unitOutput] using (congrFun h d.unitBit).symm
  -- A nontrivial intervention can move the exceptional label farther from the starting table.
  have hb := (h d (fun _ => false) hn he (d.target (fun _ => false)) rfl).1
  change rowDistance d.start (d.target (fun _ => true)) ≤
    rowDistance d.start (d.target (fun _ => false)) at hb
  rw [d.equations.target_distance _ he, d.equations.target_distance _ he] at hb
  have hc : Fintype.card J = 2 := by simp [J]
  have h₂ : hammingDist (zeroOutput J) (fun _ => true) = 2 := by
    unfold hammingDist
    simp [hc]
  rw [hc, h₂, hammingDist_self] at hb
  omega

private theorem depends : ObservationalDependence sig.{v} actual.{v} := by
  intro _
  refine ⟨ULift.{v} Unit, (fun _ => false), (fun _ => true), ?_⟩
  intro h
  exact Bool.false_ne_true (congrFun h ⟨()⟩)

def source : Registration arena.{u,v,w} (type_of% @target_nearest.{u,v,w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@target_nearest.{u,v,w}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@target_nearest.{u,v,w}) (Realization sig.{v}) Unit Unit where
  unitName := .str ``target_nearest "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w}⟩
  objectArena := .source ⟨arena.{u,v,w}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v,w} ⟨source.{u,v,w}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ z => z) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.BooleanBlockWithheldSchedule.Completion
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end NearestCompletion

end
end Reg.D5.S3.Observer.Separation.BooleanBlockWithheldSchedule.Completion
