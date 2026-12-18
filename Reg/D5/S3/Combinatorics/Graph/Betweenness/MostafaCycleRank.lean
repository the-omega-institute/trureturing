import D5.S3.Combinatorics.Graph.Betweenness.MostafaCycleRank
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Edge cardinality in the attained cycle-rank clause. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Betweenness.MostafaCycleRank

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph MostafaPerfectReversal

universe u

private abbrev edgeSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => Finset (Sym2 (Fin 8))) (fun _ => ℕ)

private def actual : Realization edgeSignature :=
  realize edgeSignature (fun _ _ edges => edges.card) (fun e => nomatch e)

private def zero : Realization edgeSignature :=
  realize edgeSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := edgeSignature
  Law R :=
    (∀ {V : Type u} [Fintype V] [LinearOrder V] (G : SimpleGraph V)
      [DecidableRel G.Adj], G.Connected → Reverses G →
      6 ≤ G.edgeFinset.card + 1 - Fintype.card V) ∧
    (∃ G : SimpleGraph (Fin 8), letI := Classical.decRel G.Adj
      G.Connected ∧ Reverses G ∧ R.readout () () G.edgeFinset + 1 - Fintype.card (Fin 8) = 6)

private theorem zeroFails : ¬ arena.{u}.Law zero := by
  intro h
  obtain ⟨_, _, _, hbad⟩ := h.2
  change 0 + 1 - Fintype.card (Fin 8) = 6 at hbad
  omega

private theorem dependence : ObservationalDependence edgeSignature actual := by
  intro i
  refine ⟨(), ∅, {s(0, 1)}, ?_⟩
  simp [actual, realize]

def family : Registration arena.{u}
    (type_of% @_root_.MostafaCycleRank.minimum_cycle_rank_all_orders.{u}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨_root_.MostafaCycleRank.minimum_cycle_rank_all_orders, zero, zeroFails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.{u}.Law actual zero zeroFails
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.MostafaCycleRank.minimum_cycle_rank_all_orders.{u})
    (Realization edgeSignature) Unit Unit where
  unitName := `MostafaCycleRank.minimum_cycle_rank_all_orders.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize edgeSignature (fun _ _ edges => edges.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Betweenness.MostafaCycleRank
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "body", "arg", "arg", "fn", "arg", "fn", "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false
    }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit

end Reg.D5.S3.Combinatorics.Graph.Betweenness.MostafaCycleRank
