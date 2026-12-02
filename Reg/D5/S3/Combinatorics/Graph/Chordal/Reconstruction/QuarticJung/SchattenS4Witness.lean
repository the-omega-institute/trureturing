import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Witness
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The Pauli-block sites impose a lower bound on the observed fourth-power radius. -/

namespace Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Witness

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit SimpleGraph.QuarticJung Matrix Complex

noncomputable section

private abbrev sig : Signature := signature Unit (fun _ => ℝ) (fun _ => ℝ → Prop)

private def actual : Realization sig :=
  realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e)

private def rejected : Realization sig :=
  realize sig (fun _ _ _ _ => False) (fun e => nomatch e)

private theorem dependence : ObservationalDependence sig actual := by
  intro _
  refine ⟨(), 0, 1, fun h => ?_⟩
  have he : ((0 : ℝ) ≤ 0) = ((1 : ℝ) ≤ 0) := congrFun h 0
  exact (not_le_of_gt zero_lt_one) (Eq.mp he le_rfl)

private abbrev witnessArena : Arena where
  signature := sig
  Law R :=
    (∀ i, (schattenWitness i).IsHermitian) ∧
    (∀ i, schatten4Pow (schattenWitness i) = 255459 / 2048) ∧
    (∀ i j, i ≠ j → schatten4Pow (schattenWitness i - schattenWitness j) = 49953 / 64) ∧
    (∑ i : Fin 4, (schattenWitness i) ^ 3 = 0) ∧
    (∀ Z : Matrix6, ∃ i, R.readout () () (255459 / 2048 : ℝ) (schatten4Pow (schattenWitness i - Z)))

private theorem witnessRejected : ¬ witnessArena.Law rejected := by
  intro h
  obtain ⟨i, hi⟩ := h.2.2.2.2 0
  exact hi

def witnessFamily : Registration witnessArena (type_of% @schatten_witness) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@schatten_witness, rejected, witnessRejected⟩
  sensitivity := sensitivity witnessArena.Law actual rejected witnessRejected
  dependence := dependence

def witness : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@schatten_witness) (Realization sig) Unit Unit where
  unitName := `SimpleGraph.QuarticJung.schatten_witness.__information_unit
  realizationName := ``witnessFamily
  realizationSource := none
  generated := false
  arena := .source ⟨witnessArena⟩
  objectArena := .source ⟨witnessArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source witnessArena ⟨witnessFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ a b => a ≤ b) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Witness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "arg", "arg", "arg", "body", "arg", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.SchattenS4Witness
