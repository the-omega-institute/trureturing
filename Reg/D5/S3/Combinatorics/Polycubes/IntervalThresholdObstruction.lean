import D5.S3.Combinatorics.Polycubes.IntervalThresholdObstruction
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The count of membership changes in a threshold row listing. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Polycubes.IntervalThresholdObstruction

open _root_.D5.S3.Combinatorics.Polycubes.IntervalThresholdObstruction
open _root_.D5.S3.Combinatorics.Polycubes.IntervalRowFiber
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ a b => a < b) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k n : ℕ} (weights : Fin k → ℕ) (quota : ℕ)
    (rows : Fin (n + 1) → Finset (Fin k))
    (_ : ∀ S, minimalWinner weights quota S ↔ ∃ i, rows i = S)
    (X M : Finset (Fin k)) (x : Fin 3 ↪ Fin k)
    (_ : ∀ i, x i ∉ X) (_ : ∀ i, x i ∈ M)
    (_ : ¬ winning weights quota X) (_ : ∀ i, winning weights quota (insert (x i) X))
    (_ : minimalWinner weights quota M),
    ∃ j : Fin 3, R.readout () () 2 (changes (fun i c => decide (c ∈ rows i)) (x j)).card

private def weights (i : Fin 4) : ℕ := if i = 3 then 2 else 1

private def rows (i : Fin 4) : Finset (Fin 4) :=
  Fin.lastCases {0, 1, 2} (fun j : Fin 3 => {j.castSucc, 3}) i

private def axes : Fin 3 ↪ Fin 4 :=
  ⟨Fin.castSucc, fun _ _ h => Fin.ext (congrArg (fun i : Fin 4 => i.val) h)⟩

private theorem reject_false : ¬ arena.Law rejected := by
  intro law
  have complete : ∀ S, minimalWinner weights 3 S ↔ ∃ i, rows i = S := by
    unfold minimalWinner winning
    decide +kernel
  have lost : ¬ winning weights 3 {3} := by unfold winning; decide +kernel
  have one_axis : ∀ i, winning weights 3 (insert (axes i) {3}) := by
    unfold winning
    decide +kernel
  have minimal : minimalWinner weights 3 {0, 1, 2} := by
    unfold minimalWinner winning
    decide +kernel
  obtain ⟨_, rejected⟩ := law weights 3 rows complete {3} {0, 1, 2} axes
    (by decide +kernel) (by decide +kernel) lost one_axis minimal
  exact rejected

def family : Registration arena (type_of% @threshold_three_extensions_obstruct_two_changes) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@threshold_three_extensions_obstruct_two_changes, rejected, reject_false⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ reject_false
  dependence := by
    intro _
    refine ⟨(), 0, 1, ?_⟩
    intro same
    have impossible : (1 : ℕ) < 1 := Eq.mp (congrFun same 1) (by decide : (0 : ℕ) < 1)
    exact lt_irrefl _ impossible

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@threshold_three_extensions_obstruct_two_changes) (Realization signature) Unit Unit where
  unitName := Lean.Name.str (Lean.Name.str
    `D5.S3.Combinatorics.Polycubes.IntervalThresholdObstruction
    "threshold_three_extensions_obstruct_two_changes") "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Polycubes.IntervalThresholdObstruction.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ a b => a < b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.IntervalThresholdObstruction
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Polycubes.IntervalThresholdObstruction
