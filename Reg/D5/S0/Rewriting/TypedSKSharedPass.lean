import D5.S0.Rewriting.TypedSKSharedPass
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKSharedPass

open _root_.Complexity.StackMachine
open _root_.D5.S0.Rewriting.TypedSKSharedPass
open _root_.D5.S0.Rewriting.TypedSK (Ty Term)
open _root_.D5.S0.Rewriting.TypedSK.Normalization (step?)
open _root_.D5.S0.Rewriting.TypedSKRootRewrite (slots)
open _root_.D5.S0.Rewriting.TypedSKCodec (encodeInput decodeInput decodeInput_encodeInput)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev readoutSignature : Signature :=
  signature (List Ty) (fun _ => Term) (fun _ => Nat → Observation)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ Γ t => runFrame Γ t)
    (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (Γ : List Ty) (t : Term), Correct Γ t (O.readout () Γ t)

private theorem normal (i : Nat) :
    ∃ n, ∀ fuel, n ≤ fuel → runFrame [] (.var i) fuel =
      some (true, slots (encodeInput [] (.var i)) [] [] [] []) := by
  have h := (pass_run [] (.var i)).1
  have noStep : step? (.var i) = none := rfl
  unfold Round at h
  rw [noStep] at h
  obtain ⟨n, _, run⟩ := h
  exact ⟨n, fun fuel hf => by rw [run, if_pos hf]⟩

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  have h := (law [] (.var 0)).1
  have noStep : step? (.var 0) = none := rfl
  unfold Round at h
  rw [noStep] at h
  obtain ⟨n, _, run⟩ := h
  have bad := run n
  rw [if_pos (Nat.le_refl _)] at bad
  cases bad

private theorem actual_depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨[], .var 0, .var 1, ?_⟩
  dsimp only [actual, realize]
  intro bad
  obtain ⟨n, left⟩ := normal 0
  obtain ⟨m, right⟩ := normal 1
  have same := congrFun bad (max n m)
  have eq := (left _ (Nat.le_max_left n m)).symm.trans (same.trans (right _ (Nat.le_max_right n m)))
  have words : encodeInput [] (.var 0) = encodeInput [] (.var 1) :=
    congrArg (fun pair : Bool × Registers 4 => pair.2 0) (Option.some.inj eq)
  have terms := congrArg decodeInput words
  rw [decodeInput_encodeInput, decodeInput_encodeInput] at terms
  have impossible := congrArg Prod.snd (Option.some.inj terms)
  cases impossible

def family : Registration arena (type_of% @pass_run) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@pass_run, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pass_run) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKSharedPass.pass_run.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKSharedPass.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ Γ t => runFrame Γ t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKSharedPass
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S0.Rewriting.TypedSKSharedPass
