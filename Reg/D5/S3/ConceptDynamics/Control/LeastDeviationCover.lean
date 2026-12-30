import D5.S3.ConceptDynamics.Control.LeastDeviationCover
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Exact source registrations for the horizon and default-action readouts. -/

namespace Reg.D5.S3.ConceptDynamics.Control.LeastDeviationCover

open _root_.D5.S3.ConceptDynamics.Control.LeastDeviationCover
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.UniverseSingleReadout (signature sensitivity)
open LeanInformationAudit Set

set_option autoImplicit false
universe u v w z p q
noncomputable section

namespace Horizon

private abbrev sig := signature Unit (fun _ => ℕ) (fun _ => ℕ)
private def actual : Realization sig := realize sig (fun _ _ x => x) (fun e => nomatch e)
private def erased : Realization sig := realize sig (fun _ _ _ => 0) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig
  Law readout :=
    ∀ {X : Type u} {A : Type v} {O : Type w} {Y : Type z}
      (read : Observation X A O) (base : A) (target : X → Y)
      (n : ℕ) (h : List (A × O)) (B : Set X),
      (Feasible read target n h B ↔ canRecover read target (readout.readout () () n) h B) ∧
      (Feasible read target n h B →
        IsLeast {S : Set X | ∃ p : Policy A O n, Success read target h B p ∧
          touches read base h B p = S} (leastTouch read base target n h B) ∧
        leastTouch read base target n h B = lastRescueCover read base target n h B)

private theorem bad : ¬ arena.{u,v,w,z}.Law erased := by
  intro law
  let read : Observation (ULift.{u} Bool) (ULift.{v} Unit) (ULift.{w} Bool) :=
    fun _ _ x => ⟨x.down⟩
  let target (x : ULift.{u} Bool) : ULift.{z} Bool := ⟨x.down⟩
  let base : ULift.{v} Unit := ⟨()⟩
  let plan : Policy (ULift.{v} Unit) (ULift.{w} Bool) 1 := .step base (fun _ => .stop)
  have h : Success read target [] univ plan := by
    intro x y eq
    change [(base, (⟨(x : ULift Bool).down⟩ : ULift.{w} Bool))] =
      [(base, (⟨(y : ULift Bool).down⟩ : ULift.{w} Bool))] at eq
    simp only [List.cons.injEq, Prod.mk.injEq, true_and, ULift.up_inj] at eq
    exact ULift.ext eq.1
  have impossible := (law read base target 1 [] univ).1.mp ⟨plan, h⟩
  have eq : target ⟨false⟩ = target ⟨true⟩ :=
    impossible ⟨false⟩ (mem_univ _) ⟨true⟩ (mem_univ _)
  exact Bool.false_ne_true (congrArg ULift.down eq)

def source : Registration arena.{u,v,w,z} (type_of% @least_deviation_cover.{u,v,w,z}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@least_deviation_cover.{u,v,w,z}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := fun _ => ⟨(), 0, 1, Nat.zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@least_deviation_cover.{u,v,w,z}) (Realization sig) Unit Unit where
  unitName := .str ``least_deviation_cover "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w,z}⟩
  objectArena := .source ⟨arena.{u,v,w,z}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v,w,z} ⟨source.{u,v,w,z}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Control.LeastDeviationCover
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "fn", "arg"]
      stateBinder := 7
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Horizon


namespace LastAction

private abbrev sig := signature (Type v) id id
private def actual : Realization sig.{v} := realize sig (fun _ _ x => x) (fun e => nomatch e)
private def erased : Realization sig.{v} :=
  realize sig (fun _ _ x => Classical.choice ⟨x⟩) (fun e => nomatch e)

set_option linter.checkUnivs false in
private abbrev arena : Arena where
  signature := sig.{v}
  Law out :=
    ∀ {X : Type u} {A : Type v} {O : Type w} {Y : Type z} {H : Type p} {C : Type q}
      (history : X → H) (compress : H → C) (read : A → X → O) (target : X → Y) (base : A),
      ((∃ select : C → A, LastSuccess history compress read target select) ↔
        ∀ k, ∃ a, ClassGood history compress read target k a) ∧
      ((∀ k, ∃ a, ClassGood history compress read target k a) →
        IsLeast {S : Set X | ∃ select : C → A, LastSuccess history compress read target select ∧
          {x | select (compress (history x)) ≠ base} = S}
          (forcedClasses history compress read target (out.readout () A base)))

private theorem bad : ¬ arena.{u,v,w,z,p,q}.Law erased.{v} := by
  intro law
  let history (_ : ULift.{u} Bool) : ULift.{p} Unit := ⟨()⟩
  let compress (_ : ULift.{p} Unit) : ULift.{q} Unit := ⟨()⟩
  let read (a : ULift.{v} Bool) (x : ULift.{u} Bool) : ULift.{w} Bool := ⟨a.down && x.down⟩
  let target (x : ULift.{u} Bool) : ULift.{z} Bool := ⟨x.down⟩
  have good (k : ULift.{q} Unit) : ClassGood history compress read target k ⟨true⟩ := by
    intro x y _ _ e
    apply ULift.ext
    simpa only [read, Bool.true_and] using congrArg ULift.down e
  have common (k : ULift.{q} Unit) : ∃ a, ClassGood history compress read target k a :=
    ⟨⟨true⟩, good k⟩
  let S := forcedClasses history compress read target
    (erased.{v}.readout () (ULift.{v} Bool) ⟨true⟩)
  have same : S = forcedClasses history compress read target
      (erased.{v}.readout () (ULift.{v} Bool) ⟨false⟩) := rfl
  have signal := (law history compress read target (⟨true⟩ : ULift.{v} Bool)).2 common
  have quiet := (law history compress read target (⟨false⟩ : ULift.{v} Bool)).2 common
  let pick (k : ULift.{q} Unit) : ULift.{v} Bool := ⟨true⟩
  have ok : LastSuccess history compress read target pick := by
    intro x y eq
    apply ULift.ext
    simpa only [read, pick, Bool.true_and] using congrArg ULift.down (congrArg Prod.snd eq)
  have touch_empty : {x | pick (compress (history x)) ≠ (⟨true⟩ : ULift.{v} Bool)} = ∅ := by
    ext x
    simp [pick]
  have empty : S ⊆ ∅ := signal.2 ⟨pick, ok, touch_empty⟩
  have quiet_attained := quiet.1
  rw [← same] at quiet_attained
  obtain ⟨p, hp, his⟩ := quiet_attained
  have at_default : p (compress (history ⟨false⟩)) = (⟨false⟩ : ULift.{v} Bool) := by
    by_contra hne
    apply empty (a := (⟨false⟩ : ULift.{u} Bool))
    rw [← his]
    exact hne
  have eq : target ⟨false⟩ = target ⟨true⟩ := hp (a := ⟨false⟩) (b := ⟨true⟩) (by
    change (history ⟨false⟩, read (p (compress (history ⟨false⟩))) ⟨false⟩) =
      (history ⟨true⟩, read (p (compress (history ⟨true⟩))) ⟨true⟩)
    have he : compress (history ⟨true⟩) = compress (history ⟨false⟩) := rfl
    rw [he, at_default]
    rfl)
  exact Bool.false_ne_true (congrArg ULift.down eq)

def source : Registration arena.{u,v,w,z,p,q} (type_of% @compressed_last_action.{u,v,w,z,p,q}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@compressed_last_action.{u,v,w,z,p,q}, erased, bad⟩
  sensitivity := sensitivity arena.Law actual erased bad
  dependence := fun _ => ⟨ULift.{v} Bool, (⟨false⟩ : ULift.{v} Bool), (⟨true⟩ : ULift.{v} Bool), fun h => Bool.false_ne_true (congrArg ULift.down h)⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@compressed_last_action.{u,v,w,z,p,q}) (Realization sig.{v}) Unit Unit where
  unitName := .str ``compressed_last_action "audit"
  realizationName := ``source
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v,w,z,p,q}⟩
  objectArena := .source ⟨arena.{u,v,w,z,p,q}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u,v,w,z,p,q} ⟨source.{u,v,w,z,p,q}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ x => x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.ConceptDynamics.Control.LeastDeviationCover
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "body", "arg", "body", "arg", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end LastAction

end

end Reg.D5.S3.ConceptDynamics.Control.LeastDeviationCover
