import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Nadler.NadlerFiniteState
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Nadler.NadlerFiniteState

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

abbrev Params := Σ _ : Nat, List Nadler.Pattern

abbrev CountSignature := Reg.Support.SingleDependentReadout.signature
  Params (fun _ => Nat) (fun _ => Nat)

def countActual : Realization CountSignature :=
  realize CountSignature (fun _ p n => Nadler.count p.1 p.2 n) (fun e => nomatch e)

def countShifted : Realization CountSignature :=
  realize CountSignature (fun _ p n => Nadler.count p.1 p.2 n + 1) (fun e => nomatch e)

abbrev countArena : Arena where
  signature := CountSignature
  Law r := ∀ (m : Nat) (forbidden : List Nadler.Pattern) (n : Nat),
    r.readout () ⟨m, forbidden⟩ n = Nat.card (Nadler.Permutations m n forbidden)

private theorem count_rejects_shift : ¬ countArena.Law countShifted := by
  intro h
  have impossible (m : Nat) (forbidden : List Nadler.Pattern) (n : Nat) : False := by
    have he := h m forbidden n
    change Nadler.count m forbidden n + 1 = _ at he
    have eq := he.trans (Nadler.count_eq m forbidden n).symm
    exact (Nat.ne_of_gt (Nat.lt_succ_self _)) eq
  exact impossible 0 [] 0

-- At a fixed zero jump bound the empty word contributes one and length two contributes zero.
private theorem count_dependence : ObservationalDependence CountSignature countActual := by
  intro role
  refine ⟨⟨0, []⟩, 0, 2, ?_⟩
  simp only [countActual, realize]
  rw [Nadler.count_eq 0 [] 0, Nadler.count_eq 0 [] 2]
  have : Subsingleton (Nadler.Permutations 0 0 []) :=
    Subtype.val_injective.subsingleton
  have : Nonempty (Nadler.Permutations 0 0 []) :=
    ⟨⟨Equiv.refl _, ⟨fun i => Fin.elim0 i, by simp⟩⟩⟩
  have : IsEmpty (Nadler.Permutations 0 2 []) := ⟨fun p => by
    have h : -(0 : ℤ) ≤ Nadler.Jump p.val (0 : Fin 2) ∧
        Nadler.Jump p.val (0 : Fin 2) ≤ (0 : ℤ) := p.property.1 0
    have hj : Nadler.Jump p.val (0 : Fin 2) = 0 := by omega
    have he : ((p.val (1 : Fin 2)).val : ℤ) - (p.val (0 : Fin 2)).val = 0 := by
      simpa [Nadler.Jump] using hj
    have he' : p.val (1 : Fin 2) = p.val (0 : Fin 2) := Fin.ext (by omega)
    exact (by decide : (1 : Fin 2) ≠ 0) (p.val.injective he')⟩
  rw [Nat.card_unique, Nat.card_of_isEmpty]
  decide

def countSourceRegistration : Registration countArena (type_of% Nadler.count_eq) := {
  actual := countActual
  bridge := Iff.rfl
  variation := ⟨Nadler.count_eq, countShifted, count_rejects_shift⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ count_rejects_shift
  dependence := count_dependence }


noncomputable def countBinding :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@Nadler.count_eq) (Realization CountSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Nadler.NadlerFiniteState.count_unit
  realizationName := `Reg.D5.S3.Combinatorics.Nadler.NadlerFiniteState.countSourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨countArena⟩
  objectArena := .source ⟨countArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source countArena ⟨countSourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize CountSignature
    (fun _ p n => Nadler.count p.1 p.2 n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Nadler.NadlerFiniteState
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }


abbrev MarkParams := Σ n : Nat, Fin n

abbrev MarkSignature := Reg.Support.SingleDependentReadout.signature
  MarkParams (fun p => Fin p.1) (fun _ => Bool)

def markActual : Realization MarkSignature :=
  realize MarkSignature (fun _ p i => WordTracks.mark p.2 i) (fun e => nomatch e)

def markFalse : Realization MarkSignature :=
  realize MarkSignature (fun _ _ _ => false) (fun e => nomatch e)

abbrev markArena : Arena where
  signature := MarkSignature
  Law r := ∀ {n : Nat} (x i : Fin n), r.readout () ⟨n, x⟩ i = true ↔ i = x

private theorem mark_rejects_false : ¬ markArena.Law markFalse := by
  intro h
  exact Bool.noConfusion ((h (0 : Fin 1) 0).mpr rfl)

private theorem mark_dependence : ObservationalDependence MarkSignature markActual := by
  intro ⟨⟩
  exact ⟨⟨2, 0⟩, 0, 1, by decide⟩

def markSourceRegistration : Registration markArena (type_of% @WordTracks.mark_spec) := {
  actual := markActual
  bridge := Iff.rfl
  variation := ⟨@WordTracks.mark_spec, markFalse, mark_rejects_false⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ mark_rejects_false
  dependence := mark_dependence }

noncomputable def markBinding :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@WordTracks.mark_spec) (Realization MarkSignature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Nadler.NadlerFiniteState.mark_unit
  realizationName := `Reg.D5.S3.Combinatorics.Nadler.NadlerFiniteState.markSourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨markArena⟩
  objectArena := .source ⟨markArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source markArena ⟨markSourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize MarkSignature
    (fun _ p i => WordTracks.mark p.2 i) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Nadler.NadlerFiniteState
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end Reg.D5.S3.Combinatorics.Nadler.NadlerFiniteState
