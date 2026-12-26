import D5.S1.Dynamics.PeriodicOrbits.TwistedWordShift
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

namespace Reg.D5.S1.Dynamics.PeriodicOrbits.TwistedWordShift

open _root_.D5.S1.Dynamics.PeriodicOrbits.TwistedWordShift
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Function LeanInformationAudit

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

private abbrev signature : Signature where
  Params := Σ _ : Type u, Σ _ : Nat, Nat
  State p := (Fin p.2.1 → p.1) → Fin p.2.1 → p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := (Fin p.2.1 → p.1) → Fin p.2.1 → p.1
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ p shift => shift^[p.2.2]) (fun e => nomatch e)

private def zeroSteps : Realization signature.{u} :=
  realize signature (fun _ _ _ => id) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {A : Type u} {n : Nat} (positive : 0 < n) (twist : A → A)
    (word : Fin n → A) (steps : Nat) (i : Fin n),
    R.readout () ⟨A, n, steps⟩ (twistedShift positive twist) word i =
      (twist^[(i.val + steps) / n]) (word ⟨(i.val + steps) % n, Nat.mod_lt _ positive⟩)

private theorem zero_steps_rejected : ¬ arena.{u}.Law zeroSteps := by
  intro bad
  let toggle : ULift.{u} Bool → ULift.{u} Bool := fun x => ⟨!x.down⟩
  let zeroWord : Fin 1 → ULift.{u} Bool := fun _ => ⟨false⟩
  have h := bad (n := 1) (by decide) toggle zeroWord 1 0
  have hBit := congrArg ULift.down h
  change false = true at hBit
  cases hBit

private theorem actual_dependence : ObservationalDependence signature.{u} actual := by
  intro role
  refine ⟨⟨ULift.{u} Bool, 1, 1⟩, id, (fun _ _ => ⟨true⟩), ?_⟩
  intro h
  have hBit := congrArg (fun f : (Fin 1 → ULift.{u} Bool) → Fin 1 → ULift.{u} Bool =>
    (f (fun _ => ⟨false⟩) 0).down) h
  change false = true at hBit
  cases hBit

def family : Registration arena.{u} (type_of% @iterate_twistedShift_apply.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@iterate_twistedShift_apply.{u}, zeroSteps, zero_steps_rejected⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨zeroSteps, ?_, rfl, zero_steps_rejected⟩
      intro other hne
      exact (hne (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := actual_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@iterate_twistedShift_apply.{u}) (Realization signature.{u}) Unit Unit where
  unitName := `D5.S1.Dynamics.PeriodicOrbits.TwistedWordShift.iterate_twistedShift_apply.audit
  realizationName := `Reg.D5.S1.Dynamics.PeriodicOrbits.TwistedWordShift.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p shift => shift^[p.2.2]) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Dynamics.PeriodicOrbits.TwistedWordShift
    definition := none
    coordinates := #[0, 1, 5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg", "fn", "fn"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }]

end Reg.D5.S1.Dynamics.PeriodicOrbits.TwistedWordShift
