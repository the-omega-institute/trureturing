import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity.Parity
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity.Parity

open _root_.EqualIndegreeParity _root_.EqualIndegreeParity.Parity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

noncomputable section

namespace regular_of_sorted_alternating

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature ((n : ℕ) × Fin n) (fun p => Finset (Fin p.1)) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ p s => inducedIndegree s p.2) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {n k : ℕ} {s : Finset (Fin n)} (hs : s.card = 2 * k + 1)
      (_halt : AlternatingParity (s.orderEmbOfFin hs)),
    ∀ v ∈ s, R.readout () ⟨n, v⟩ s = k

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have hs : ({(0 : Fin 1)} : Finset (Fin 1)).card = 2 * 0 + 1 := rfl
  have halt : AlternatingParity (({(0 : Fin 1)} : Finset (Fin 1)).orderEmbOfFin hs) := by
    unfold AlternatingParity
    intro i
    exact Fin.elim0 i
  have impossible := h hs halt 0 (by simp)
  change 1 = 0 at impossible
  exact Nat.one_ne_zero impossible

def registration : Registration arena (type_of% (@_root_.EqualIndegreeParity.Parity.regular_of_sorted_alternating)) := by
  refine {
    actual := actual
    bridge := Iff.rfl
    variation := ⟨@_root_.EqualIndegreeParity.Parity.regular_of_sorted_alternating, rejected, rejected_fails⟩
    sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_fails
    dependence := ?_ }
  intro i
  cases i
  refine ⟨⟨3, 0⟩, ({0} : Finset (Fin 3)), (Finset.univ : Finset (Fin 3)), ?_⟩
  change inducedIndegree ({0} : Finset (Fin 3)) 0 ≠ inducedIndegree Finset.univ (0 : Fin 3)
  decide

def registration_1 :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.EqualIndegreeParity.Parity.regular_of_sorted_alternating)
      (type_of% (realize signature (fun _ p s => inducedIndegree s p.2) (fun e => nomatch e))) Unit Unit := {
  unitName := Lean.Name.str `EqualIndegreeParity.Parity.regular_of_sorted_alternating "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity.Parity.regular_of_sorted_alternating.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p s => inducedIndegree s p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity.Parity
    definition := none
    coordinates := #[0,5]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `relaxedAutoImplicit, value := .bool false }] }

end regular_of_sorted_alternating

end
end Reg.D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity.Parity
