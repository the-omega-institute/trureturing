import D5.S3.ConceptDynamics.TargetRisk.CoordinateRecoveryDomain
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Source audits for the exact coordinate recovery capacity. -/

open LeanInformationAudit
open D5.S3.ConceptDynamics.TargetRisk.CoordinateRecoveryDomain
open D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Reg.Support.UniverseSingleReadout (signature sensitivity)

set_option autoImplicit false

namespace Reg.D5.S3.ConceptDynamics.TargetRisk.CoordinateRecoveryDomain

universe u v w

noncomputable section

set_option linter.checkUnivs false in
private abbrev Params := Σ I : Type u, I → Type w

set_option linter.checkUnivs false in
private abbrev Scenario := fun p : Params.{u,w} => Finset (∀ i, p.2 i)

set_option linter.checkUnivs false in
private abbrev domainSignature := signature Params.{u,w} Scenario Scenario

private def actual : Realization domainSignature.{u,w} :=
  realize domainSignature (fun _ _ S => S) (fun e => nomatch e)

private def allStates {I : Type u} (X : I → Type w) (S : Finset (∀ i, X i)) :
    Finset (∀ i, X i) := by
  classical
  exact if h : Finite (∀ i, X i) then
    letI := h
    @Finset.univ _ (Fintype.ofFinite _)
  else S

private def upperRejected : Realization domainSignature.{u,w} :=
  realize domainSignature (fun _ ⟨_,X⟩ S => allStates X S) (fun e => nomatch e)

private def sharpRejected : Realization domainSignature.{u,w} :=
  realize domainSignature (fun _ _ _ => ∅) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev upperArena : Arena where
  signature := domainSignature.{u,w}
  Law Q := ∀ {I : Type u} {Y : Type v} {X : I → Type w} [Fintype I] [Fintype Y]
      [Nonempty Y] [∀ i, Fintype (X i)] (S : Finset (∀ i, X i)) (label : S → Y)
      (_ : Recoverable S label),
    (Q.readout () ⟨I,X⟩ S).card ≤ capacity X (Fintype.card Y)

set_option linter.checkUnivs false in
private abbrev sharpArena : Arena where
  signature := domainSignature.{u,w}
  Law Q := ∀ {I : Type u} {Y : Type v} {X : I → Type w} [Fintype I] [Nonempty I]
      [Fintype Y] [Nonempty Y] [∀ i, Fintype (X i)],
    (∃ (S : Finset (∀ i, X i)) (label : S → Y),
      Recoverable S label ∧ (Q.readout () ⟨I,X⟩ S).card = capacity X (Fintype.card Y)) ↔
    ∀ i, Fintype.card Y ≤ Fintype.card (X i)

private abbrev Axis := ULift.{u} Bool
private abbrev Label := ULift.{v} Bool
private abbrev Letter := ULift.{w} Bool
private abbrev Axes := fun _ : Axis.{u} => Letter.{w}

private theorem upper_bad : ¬ upperArena.{u,v,w}.Law upperRejected.{u,w} := by
  classical
  intro h
  let diag : Label.{v} ↪ (∀ i, Axes.{u,w} i) :=
    ⟨fun b _ => ULift.up b.down, fun {a b} e =>
      ULift.ext (congrArg (fun l : Letter.{w} => l.down) (congrFun e (ULift.up false)))⟩
  let S : Finset (∀ i, Axes.{u,w} i) := Finset.univ.map diag
  let label : S → Label.{v} := fun p => ULift.up (p.1 (ULift.up false)).down
  have hS : Recoverable S label := by
    constructor
    · intro b
      exact ⟨⟨diag b, Finset.mem_map_of_mem _ (Finset.mem_univ b)⟩, by cases b; rfl⟩
    · intro i
      refine ⟨fun x => ULift.up x.down, fun p => ?_⟩
      obtain ⟨b, _, hb⟩ := Finset.mem_map.mp p.property
      simp only [label, ← hb]
      rfl
  have bad := h S label hS
  change (allStates Axes.{u,w} S).card ≤ capacity Axes.{u,w} (Fintype.card Label.{v}) at bad
  have he : allStates Axes.{u,w} S = Finset.univ := by
    unfold allStates
    rw [dite_eq_left (inferInstance : Finite (∀ i, Axes.{u,w} i))]
    ext
    simp
  rw [he] at bad
  simp [capacity, Fintype.card_pi, Fintype.card_ulift, Axes] at bad

private theorem sharp_bad : ¬ sharpArena.{u,v,w}.Law sharpRejected.{u,w} := by
  classical
  intro h
  let X : ULift.{u} Unit → Type w := fun _ => ULift.{w} Unit
  have h' := h (I := ULift.{u} Unit) (Y := ULift.{v} Unit) (X := X)
  obtain ⟨S, label, hrec, hc⟩ := h'.mpr (by intro i; simp [X])
  change (∅ : Finset (∀ i, X i)).card = capacity X (Fintype.card (ULift.{v} Unit)) at hc
  simp [capacity, X] at hc

private theorem actual_depends : ObservationalDependence domainSignature.{u,w} actual.{u,w} := by
  classical
  intro _
  let X : ULift.{u} Unit → Type w := fun _ => ULift.{w} Unit
  refine ⟨⟨ULift.{u} Unit,X⟩, ∅, {fun _ => ULift.up ()}, ?_⟩
  exact (Finset.singleton_ne_empty _).symm

def upperSource.{U,V,W} : Registration upperArena.{U,V,W} (type_of% @card_le.{U,V,W}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@card_le.{U,V,W}, upperRejected, upper_bad⟩
  sensitivity := sensitivity upperArena.Law actual upperRejected upper_bad
  dependence := actual_depends

def sharpSource.{U,V,W} : Registration sharpArena.{U,V,W} (type_of% @attainment_iff.{U,V,W}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@attainment_iff.{U,V,W}, sharpRejected, sharp_bad⟩
  sensitivity := sensitivity sharpArena.Law actual sharpRejected sharp_bad
  dependence := actual_depends

def upperAudit.{U,V,W} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@card_le.{U,V,W}) (Realization domainSignature.{U,W}) Unit Unit where
  unitName := .str ``card_le "audit"
  realizationName := ``upperSource
  realizationSource := none
  generated := false
  arena := .source ⟨upperArena.{U,V,W}⟩
  objectArena := .source ⟨upperArena.{U,V,W}⟩
  catalog := .anonymous
  localNames := false
  realization := .source upperArena.{U,V,W} ⟨upperSource.{U,V,W}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize domainSignature.{U,W} (fun _ _ S => S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.TargetRisk.CoordinateRecoveryDomain
    definition := none
    coordinates := #[0,2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def sharpAudit.{U,V,W} : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@attainment_iff.{U,V,W}) (Realization domainSignature.{U,W}) Unit Unit where
  unitName := .str ``attainment_iff "audit"
  realizationName := ``sharpSource
  realizationSource := none
  generated := false
  arena := .source ⟨sharpArena.{U,V,W}⟩
  objectArena := .source ⟨sharpArena.{U,V,W}⟩
  catalog := .anonymous
  localNames := false
  realization := .source sharpArena.{U,V,W} ⟨sharpSource.{U,V,W}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize domainSignature.{U,W} (fun _ _ S => S) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.TargetRisk.CoordinateRecoveryDomain
    definition := none
    coordinates := #[0,2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg",
        "arg", "body", "arg", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms upperAudit
#print axioms sharpAudit

end

end Reg.D5.S3.ConceptDynamics.TargetRisk.CoordinateRecoveryDomain
