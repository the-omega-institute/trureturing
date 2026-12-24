import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource
import Reg.Support.SingleDependentReadout

/-! The labeling polynomial as a target-dependent observation. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource

open _root_.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout
open MvPolynomial

abbrev Parameters := Σ n : ℕ, LoopedGraph (Fin n)

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Parameters
    (fun p => LoopedGraph (Fin p.1)) (fun p => MvPolynomial (Fin p.1) ℚ)

def actual : Realization signature :=
  realize signature (fun _ p H => hChromatic p.2 H) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ {n : ℕ} (G H : LoopedGraph (Fin n)),
    R.readout () ⟨n, G⟩ H ∈ symmetricDegree n

private def complete (n : ℕ) : LoopedGraph (Fin n) := ⟨fun _ _ => True, fun {_ _} h => h⟩

private def empty (n : ℕ) : LoopedGraph (Fin n) := ⟨fun _ _ => False, fun {_ _} h => h⟩

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hp : (1 : MvPolynomial (Fin 1) ℚ).IsHomogeneous 1 := (h (complete 1) (empty 1)).2
  have hz := hp.coeff_eq_zero (d := 0) (by simp)
  simp at hz

private theorem actual_dependence : ObservationalDependence signature actual := by
  classical
  intro i
  refine ⟨⟨1, complete 1⟩, empty 1, complete 1, ?_⟩
  intro h
  have he := congrArg (eval (fun _ : Fin 1 => (1 : ℚ))) h
  change eval _ (hChromatic (complete 1) (empty 1)) =
    eval _ (hChromatic (complete 1) (complete 1)) at he
  have hempty : IsEmpty (Hom (complete 1) (empty 1)) :=
    ⟨fun f => f.map_rel (a := 0) (b := 0) trivial⟩
  have hnonempty : Nonempty (Hom (complete 1) (complete 1)) :=
    ⟨⟨id, fun _ => trivial⟩⟩
  let := Fintype.ofFinite (Hom (complete 1) (empty 1))
  let := Fintype.ofFinite (Hom (complete 1) (complete 1))
  have hpos : 0 < Fintype.card (Hom (complete 1) (complete 1)) := Fintype.card_pos
  unfold hChromatic at he
  simp at he
  exact (Nat.ne_of_gt hpos) (by exact_mod_cast he.symm)

def source_registration : Registration arena (type_of% (@hChromatic_mem_symmetricDegree)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@hChromatic_mem_symmetricDegree, rejected, rejected_law⟩
  sensitivity := sensitivity arena.Law actual rejected rejected_law
  dependence := actual_dependence

def registration :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@hChromatic_mem_symmetricDegree) (Realization signature) Unit Unit where
  unitName := .str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource
    "hChromatic_mem_symmetricDegree_unit"
  realizationName := .str `Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource
    "source_registration"
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source_registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p H => hChromatic p.2 H) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource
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

end Reg.D5.S3.Combinatorics.Graph.Homomorphisms.LinPiersonFixedSource
