import D5.S3.Combinatorics.Graph.HoffmanLondon.SevenCounts
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The depth-indexed count of neighbors as an observation on vertices of the branching tree. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.HoffmanLondon.SevenCounts

open _root_.D5.S3.Combinatorics.Graph.HoffmanLondon
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Fin 4) (fun _ => BVertex) (fun _ => ℕ)

private noncomputable def actual : Realization signature :=
  realize signature (fun _ d v => Nat.card {w : B.neighborSet v // BVertex.depth w = d})
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (v : BVertex) (d : Fin 4),
    R.readout () d v =
      (![![0, 27, 0, 0], ![1, 0, 9, 0], ![0, 1, 0, 81], ![0, 0, 1, 0]] : Fin 4 → Fin 4 → ℕ)
        (BVertex.depth v) d

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (by decide : (0 : ℕ) ≠ 27) (h BVertex.root 1)

private theorem actual_dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨1, BVertex.root, BVertex.first 0, ?_⟩
  change Nat.card {w : B.neighborSet BVertex.root // BVertex.depth w = 1} ≠
    Nat.card {w : B.neighborSet (BVertex.first 0) // BVertex.depth w = 1}
  rw [b_neighbor_card, b_neighbor_card]
  decide

noncomputable def family : Registration arena (type_of% b_neighbor_card) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨b_neighbor_card, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := actual_dependence

noncomputable def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    b_neighbor_card (Realization signature) Unit Unit where
  unitName := Lean.Name.str ``b_neighbor_card "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature
    (fun _ d v => Nat.card {w : B.neighborSet v // BVertex.depth w = d}) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.HoffmanLondon.SevenCounts
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.HoffmanLondon.SevenCounts
