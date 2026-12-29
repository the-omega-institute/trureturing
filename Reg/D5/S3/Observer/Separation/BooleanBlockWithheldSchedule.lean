import D5.S3.Observer.Separation.BooleanBlockWithheldSchedule
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

namespace Reg.D5.S3.Observer.Separation.BooleanBlockWithheldSchedule

open _root_.D5.S3.Observer.Separation.BooleanBlockWithheldSchedule
open _root_.D5.S3.Observer.Separation.BooleanBlockWithheldSchedule.Completion
open _root_.D5.S3.Observer.Separation.BooleanBlockRowRadius
open _root_.D5.S3.Observer.Separation.BooleanBlockTeacher (Nearest)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

universe u v w

namespace Schedule

set_option linter.checkUnivs false in
private abbrev Params := Σ I : Type u, (Σ _J : Type v, I → Type w)

set_option linter.checkUnivs false in
private abbrev sig := signature Params.{u,v,w} (fun _ => ℕ) (fun _ => ℕ)
private def actual : Realization sig.{u,v,w} := realize sig (fun _ _ n => n) (fun e => nomatch e)
private def erased : Realization sig.{u,v,w} := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{u,v,w}
  Law R :=
    ∀ {I : Type u} {J : Type v} {X : I → Type w}
    [Fintype I] [DecidableEq I] [Fintype J] [∀ i, Fintype (X i)] [Nonempty I] [Nonempty J]
    (_ : ∀ i, 4 ≤ Fintype.card (X i)) (_ : ∀ i, Even (Fintype.card (X i))),
    ∃ (s : Tables I X J) (u q : Query X) (j₀ : J),
      q ≠ u ∧ s.predict u = zeroOutput J ∧ s.predict q = zeroOutput J ∧
      (∀ a, s.output a = zeroOutput J ∨ s.output a = unitOutput j₀) ∧
      Achieves s u (unitOutput j₀) .withheld (List.replicate (Fintype.card J) q) ∧
      Achieves s u (unitOutput j₀) .displayed (List.replicate (Fintype.card J + 1) q) ∧
      ∀ k : ℕ,
        (Feasible s u q (unitOutput j₀) .withheld (R.readout () ⟨I,J,X⟩ k) ↔ Fintype.card J ≤ k) ∧
        (Feasible s u q (unitOutput j₀) .displayed k ↔ Fintype.card J + 1 ≤ k) ∧
        (Feasible s u q (unitOutput j₀) .full k ↔
          (∑ i, (Fintype.card (X i) / 2 - 1)) + Fintype.card J ≤ k)

private theorem bad : ¬ arena.{u,v,w}.Law erased.{u,v,w} := by
  intro h
  let I := ULift.{u} Unit
  let J := ULift.{v} Unit
  let X : I → Type w := fun _ => ULift.{w} (Fin 4)
  have hn (i : I) : 4 ≤ Fintype.card (X i) := by simp [X]
  have he (i : I) : Even (Fintype.card (X i)) := by simpa [X] using (show Even (4 : ℕ) from ⟨2, rfl⟩)
  obtain ⟨s, u, q, j, hs⟩ := h (X := X) (J := J) hn he
  have hf := ((hs.2.2.2.2.2.2 1).1).mpr (by simp [J])
  change Feasible s u q (unitOutput j) .withheld 0 at hf
  obtain ⟨xs, hh, _, hl, _⟩ := hf
  cases xs with
  | nil => simp at hh
  | cons x xs => simp at hl

private theorem depends : ObservationalDependence sig.{u,v,w} actual.{u,v,w} :=
  fun _ => ⟨⟨ULift.{u} Unit, ULift.{v} Unit, fun _ => ULift.{w} Unit⟩, 0, 1, Nat.zero_ne_one⟩

def source : Registration arena.{u,v,w} (type_of% @sharp_schedule_lengths.{u,v,w}) where
  actual := actual.{u,v,w}
  bridge := Iff.rfl
  variation := ⟨@sharp_schedule_lengths.{u,v,w}, erased.{u,v,w}, bad⟩
  sensitivity := sensitivity arena.Law actual.{u,v,w} erased bad
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_schedule_lengths.{u,v,w}) (Realization sig.{u,v,w}) Unit Unit where
  unitName := .str ``sharp_schedule_lengths "audit"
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
  readout := some (realize sig (fun _ _ n => n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Separation.BooleanBlockWithheldSchedule
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "arg", "fn", "arg", "body", "fn", "arg", "fn", "arg", "arg"]
      stateBinder := 15
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end Schedule

namespace Restriction

private abbrev sig := signature (Type v) (fun J => J → Bool) (fun J => J → Bool)
private def actual : Realization sig.{v} := realize sig (fun _ _ z => z) (fun e => nomatch e)
private def erased : Realization sig.{v} := realize sig (fun _ _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig.{v}
  Law R := ∀ {I : Type u} {J : Type v} {X : I → Type w}
    (v : J → Bool) {t s r : Tables I X J} {xs : List (Query X)},
    Path (correctsBit v) t xs s r →
    (∀ a, s.output a = zeroOutput J ∨ s.output a = v) →
    ∀ x : Query X, (∃ j₀, v = unitOutput j₀) →
    r.predict x = zeroOutput J ∨ r.predict x = R.readout () J v

private theorem bad : ¬ arena.{u,v,w}.Law erased.{v} := by
  intro h
  let I := ULift.{u} Unit
  let J := ULift.{v} Unit
  let X : I → Type w := fun _ => ULift.{w} Unit
  let j : J := ⟨()⟩
  let s : Tables I X J := ⟨fun _ _ => false, fun _ => unitOutput j⟩
  have hs := h (unitOutput j) (Path.nil (t := s) s) (fun _ => Or.inr rfl)
    (fun _ => ⟨()⟩) ⟨j, rfl⟩
  have hn (h : unitOutput j = zeroOutput J) : False := by
    simpa [unitOutput] using congrFun h j
  exact hs.elim hn hn

private theorem depends : ObservationalDependence sig.{v} actual.{v} := by
  intro _
  refine ⟨ULift.{v} Unit, (fun _ => false), (fun _ => true), ?_⟩
  intro h
  exact Bool.false_ne_true (congrFun h ⟨()⟩)

def source : Registration arena.{u,v,w} (type_of% @restricted_labels.{u,v,w}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@restricted_labels.{u,v,w}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@restricted_labels.{u,v,w}) (Realization sig.{v}) Unit Unit where
  unitName := .str ``restricted_labels "audit"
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
    owner := `D5.S3.Observer.Separation.BooleanBlockWithheldSchedule
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms audit

end Restriction

end
end Reg.D5.S3.Observer.Separation.BooleanBlockWithheldSchedule
