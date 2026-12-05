import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.TwoTonedTilings.Pell
import Reg.Support.SingleDependentReadout

/-! Whole-family audit of the constrained tiling sum as a readout of the board length. -/

namespace Reg.D5.S3.Combinatorics.TwoTonedTilings.Pell

open _root_.D5.S3.Combinatorics.TwoTonedTilings.Pell
open _root_.D5.S1.Recurrence.PellCompanionGcd (P)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ n => tilingSum n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law r := ∀ n : ℕ, r.readout () () n = P (n + 1)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact Nat.zero_ne_one (h 0)

def evidence : Registration arena (type_of% @tilingSum_eq_pell_succ) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨tilingSum_eq_pell_succ, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    cases role
    refine ⟨(), 0, 1, ?_⟩
    change tilingSum 0 ≠ tilingSum 1
    rw [tilingSum_eq_pell_succ, tilingSum_eq_pell_succ]
    decide

def audit : Contract.Registration.{_, _, _, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@tilingSum_eq_pell_succ) (Realization signature) Type Unit where
  unitName := `D5.S3.Combinatorics.TwoTonedTilings.Pell.tilingSum_eq_pell_succ.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TwoTonedTilings.Pell.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => tilingSum n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TwoTonedTilings.Pell
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.TwoTonedTilings.Pell
