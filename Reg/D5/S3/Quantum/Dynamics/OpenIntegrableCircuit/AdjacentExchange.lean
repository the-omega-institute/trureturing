import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Dynamics.OpenIntegrableCircuit.AdjacentExchange
import Reg.Support.DependentFamily

/-! The depth at the destination of an exchange, as observed by the forward unit bound. -/

namespace Reg.D5.S3.Quantum.Dynamics.OpenIntegrableCircuit.AdjacentExchange

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Dynamics.OpenIntegrableCircuit
open _root_.D5.S3.Quantum.Dynamics.OpenIntegrableCircuitDepthRefutation

set_option autoImplicit false

noncomputable section

private abbrev signature : Signature where
  Params := ℕ
  State _ := Finset ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ N T => depth N (circuit N T)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 4) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ (N : ℕ) (S T : Finset ℕ), AdjacentExchange N S T →
    R.readout () N T ≤ depth N (circuit N S) + 1 ∧
      depth N (circuit N S) ≤ depth N (circuit N T) + 1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨he, _, _, _, _, hd, _⟩ := grouped_boundary_exchange 2 1 (by decide) (by decide)
  have ht := (h _ _ _ he).1
  change 4 ≤ depth 2 (circuit 2 (Finset.Icc 1 1)) + 1 at ht
  rw [hd] at ht
  omega

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  cases i
  obtain ⟨_, _, _, _, _, hdS, hdT⟩ := grouped_boundary_exchange 3 2 (by decide) (by decide)
  refine ⟨3, Finset.Icc 1 2, insert 3 (Finset.Icc 1 1), ?_⟩
  change depth 3 (circuit 3 (Finset.Icc 1 2)) ≠
    depth 3 (circuit 3 (insert 3 (Finset.Icc 1 1)))
  rw [hdS, hdT]
  decide

def sourceRegistration : Registration arena (type_of% @depth_adjacentExchange) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨depth_adjacentExchange, rejected, rejected_law⟩
  sensitivity := ⟨fun i => ⟨rejected, fun j hj => (hj (Subsingleton.elim j i)).elim,
    rfl, rejected_law⟩, fun e => nomatch e⟩
  dependence := dependence

def registration : Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
    (@depth_adjacentExchange) (Realization signature) Unit Unit where
  unitName := `D5.S3.Quantum.Dynamics.OpenIntegrableCircuit.depth_adjacentExchange.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Dynamics.OpenIntegrableCircuit.AdjacentExchange.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ N T => depth N (circuit N T)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Dynamics.OpenIntegrableCircuit.AdjacentExchange
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Dynamics.OpenIntegrableCircuit.AdjacentExchange
