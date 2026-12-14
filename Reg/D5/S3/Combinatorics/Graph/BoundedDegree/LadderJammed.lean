import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.BoundedDegree.LadderJammed
import Reg.Support.SingleDependentReadout

/-! Observations of occupied columns and the number of configurations at each rank. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.BoundedDegree.LadderJammed

open Parking.Ladder
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Reg.Support.SingleDependentReadout
open scoped BigOperators

noncomputable section

namespace Occupancy

abbrev Parameters := Σ n : ℕ, Fin n → Finset Bool

abbrev stage := signature Parameters
  (fun p => {w : Fin p.1 → Choice // Valid p.2 w}) (fun _ => ℕ)

def actual : Realization stage :=
  realize stage (fun _ _ w => rank w.val) (fun e => nomatch e)

private def zero : Realization stage :=
  realize stage (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := stage
  Law R := ∀ {n : ℕ} (rows : Fin n → Finset Bool)
      (w : {w : Fin n → Choice // Valid rows w}),
    (jammedEquiv rows w).val.card = R.readout () ⟨n, rows⟩ w

private abbrev threeFull : Parameters := ⟨3, fun _ => Finset.univ⟩

private def split : stage.State threeFull :=
  ⟨Fin.cons (some false) (Fin.cons none (Fin.cons (some true) Fin.elim0)), by
    change ValidFrom (fun _ : Fin 3 => Finset.univ) none _
    decide +kernel⟩

private def filled : stage.State threeFull :=
  ⟨Fin.cons (some false) (Fin.cons (some true) (Fin.cons (some false) Fin.elim0)),
    by
      change ValidFrom (fun _ : Fin 3 => Finset.univ) none _
      decide +kernel⟩

private theorem zero_rejected : ¬ arena.Law zero := by
  intro h
  have h' := h threeFull.2 split
  change (jammedEquiv threeFull.2 split).val.card = 0 at h'
  rw [jammedEquiv_card] at h'
  exact (by decide +kernel : rank split.val ≠ 0) h'

def evidence : Registration arena (type_of% @jammedEquiv_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@jammedEquiv_card, zero, zero_rejected⟩
  sensitivity := sensitivity arena.Law actual zero zero_rejected
  dependence := by
    rintro ⟨⟩
    exact ⟨threeFull, split, filled, by decide +kernel⟩

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@jammedEquiv_card) (Realization stage) Unit Unit where
  unitName := `Parking.Ladder.jammedEquiv_card.audit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.BoundedDegree.LadderJammed.Occupancy.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize stage (fun _ _ w => rank w.val) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BoundedDegree.LadderJammed
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Occupancy

namespace Histogram

abbrev stage := signature (List (Finset Bool)) (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization stage :=
  realize stage (fun _ rows k => jammedRankCount rows k) (fun e => nomatch e)

private def zero : Realization stage :=
  realize stage (fun _ _ _ => 0) (fun e => nomatch e)

abbrev arena : Arena where
  signature := stage
  Law R := ∀ (rows : List (Finset Bool)) (k : ℕ),
    R.readout () rows k = ∑ b : Choice, transfer rows none b k

private theorem zero_rejected : ¬ arena.Law zero := by
  intro h
  have h' := h [] 0
  change (0 : ℕ) = ∑ b : Choice, transfer [] none b 0 at h'
  exact (by decide +kernel : (0 : ℕ) ≠ ∑ b : Choice, transfer [] none b 0) h'

def evidence : Registration arena (type_of% @jammedRankCount_eq_transfer) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@jammedRankCount_eq_transfer, zero, zero_rejected⟩
  sensitivity := sensitivity arena.Law actual zero zero_rejected
  dependence := by
    rintro ⟨⟩
    refine ⟨[], 0, 1, ?_⟩
    change jammedRankCount [] 0 ≠ jammedRankCount [] 1
    rw [jammedRankCount_eq_transfer, jammedRankCount_eq_transfer]
    decide +kernel

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    (@jammedRankCount_eq_transfer) (Realization stage) Unit Unit where
  unitName := `Parking.Ladder.jammedRankCount_eq_transfer.audit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.BoundedDegree.LadderJammed.Histogram.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize stage (fun _ rows k => jammedRankCount rows k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.BoundedDegree.LadderJammed
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Histogram

end

end Reg.D5.S3.Combinatorics.Graph.BoundedDegree.LadderJammed
