import D5.S0.Computability.WordNetwork.WordROMDispatch
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.WordROMDispatch

open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Computability.WordNetwork.WordROMDispatch
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

set_option bootstrap.genMatcherCode false in
private def leBits : Nat → Nat → Bool
  | 0, _ => true
  | _ + 1, 0 => false
  | n + 1, m + 1 => leBits n m

private theorem leBits_iff (n m : Nat) : leBits n m = true ↔ n ≤ m := by
  induction n generalizing m with
  | zero => simp [leBits]
  | succ n ih =>
    cases m with
    | zero => simp [leBits]
    | succ m => simpa only [leBits, Nat.succ_le_succ_iff] using ih m

private def ltDecision (n m : Nat) : Decidable (n < m) where
  decide := leBits (Nat.succ n) m
  reflects_decide :=
    match h : leBits (Nat.succ n) m with
    | true => (leBits_iff _ _).mp h
    | false => fun yes => Bool.noConfusion (((leBits_iff _ _).mpr yes).symm.trans h)


private theorem lt_guard {α : Type} (n m : Nat) (yes no : α) :
    @ite α (n < m) (ltDecision n m) yes no = (if n < m then yes else no) := by
  rw [show ltDecision n m = (inferInstance : Decidable (n < m)) from Subsingleton.elim _ _]

private abbrev Parameters := Σ _ : Nat, Σ _ : Word, Σ _ : Word, Word

private abbrev sig : Signature :=
  signature Parameters (fun _ => Word) (fun _ => Part (List Nat))

private def actual : Realization sig :=
  realize sig (fun _ p tag =>
    dispatch.eval [p.1, p.2.1.val, p.2.2.1.val, p.2.2.2.val, tag.val])
    (fun e => nomatch e)

private def absent : Realization sig :=
  realize sig (fun _ _ _ => Part.none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law O := ∀ (states : Nat) (state scanned next tag : Word),
    O.readout () ⟨states, state, scanned, next⟩ tag =
      Part.some
        (@ite _ (state.val < states) (ltDecision state.val states)
          (@ite _ (scanned.val < 4) (ltDecision scanned.val 4)
            (actionWords (Instruction.ofWords (states := states) (next, tag))) [2])
          [1])

private theorem absent_fails : ¬ arena.Law absent := by
  intro law
  have bad := law 0 0 0 0 0
  change Part.none = Part.some [1] at bad
  exact Part.none_ne_some _ bad

private theorem actual_depends : ObservationalDependence sig actual := by
  intro role
  cases role
  refine ⟨⟨1, 0, 0, 0⟩, 12, 13, ?_⟩
  simp only [actual, realize, dispatch_eval]
  change Part.some [4] ≠ Part.some [5]
  intro h
  have h' : [4] = [5] := Part.some_inj.mp h
  cases h'

private theorem source_law : (type_of% @dispatch_eval) ↔ arena.Law actual := by
  unfold arena
  simp only [actual, realize, lt_guard]

def family : Registration arena (type_of% @dispatch_eval) where
  actual := actual
  bridge := source_law
  variation := ⟨source_law.mp @dispatch_eval, absent, absent_fails⟩
  sensitivity := sensitivity arena.Law actual absent absent_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@dispatch_eval) (Realization sig) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.WordROMDispatch.dispatch_eval.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.WordROMDispatch.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ p tag =>
    dispatch.eval [p.1, p.2.1.val, p.2.2.1.val, p.2.2.2.val, tag.val])
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.WordROMDispatch
    definition := none
    coordinates := #[0, 1, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S0.Computability.WordNetwork.WordROMDispatch
