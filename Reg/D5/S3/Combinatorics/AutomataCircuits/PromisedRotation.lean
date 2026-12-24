import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.AutomataCircuits.PromisedRotation
import Reg.Support.DependentFamily

/-! Observe the position read in the width-three boundary. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open PromisedRotation

namespace Reg.D5.S3.Combinatorics.AutomataCircuits.PromisedRotation

noncomputable section

abbrev signature : Signature where
  Params := Unit
  State _ := Nat
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Nat
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ y => y) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law O := (∀ (i : Nat) (w : List T), triples w → i + 3 < w.length →
      w.getD (O.readout () () i) 0 = w.getD (i + 3) 0) ∧
    ∀ (n : Nat) (gs : List Gate) (out : List Nat), out.length = 30 * n →
      (∀ w, promised n w → run474 gs out w = stable474 w) →
      (compiled n gs).length = gs.length + 30 * n ∧ (projection n out).length = n ∧
      ∀ x m : List Bool, x.length = n → m.length = n →
        promised n (encode x m) ∧
        ∀ i < n, (run474 (compiled n gs) (projection n out) (x.map bit ++ m.map bit)).getD i 0 =
          bit (x.getD ((i + m.count true) % n) false)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  have h : triples [0,1,2,0,1] := by
    intro i hi
    simp at hi
    have e : i = 0 ∨ i = 1 ∨ i = 2 := by omega
    rcases e with rfl | rfl | rfl <;> decide
  have bad := law.1 1 [0,1,2,0,1] h (by decide)
  exact (by decide : (0 : T) ≠ 1) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  exact ⟨(),0,1,(by decide : (0 : Nat) ≠ 1)⟩

def source_registration : Registration arena (type_of% (@promised_rotation)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@promised_rotation, rejected, rejected_law⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, ?_, rejected_law⟩
      · intro j hj
        exact (hj (@Subsingleton.elim Unit _ j i)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := dependence

def registration : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@promised_rotation) (Realization signature) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.AutomataCircuits.PromisedRotation.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.AutomataCircuits.PromisedRotation.source_registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ F => F) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.AutomataCircuits.PromisedRotation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn","arg","body","body","body","body","fn","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.AutomataCircuits.PromisedRotation
