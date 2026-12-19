import D5.S3.Combinatorics.Graph.VertexDeletion.DabrowskiIndependentFeedback
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Graph.VertexDeletion.DabrowskiIndependentFeedback

open _root_.DabrowskiIndependentFeedback
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph

set_option autoImplicit false

noncomputable section

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => SimpleGraph (Fin 14)) (fun _ => Set ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ G => independentFeedbackSizes G) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ∅) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∃ (G : SimpleGraph (Fin 14)) (ordinary independent : ℕ),
    ¬ (starGraph (0 : Fin 4) ⊴ G) ∧
    (∃ S : Finset (Fin 14), IsIndependentFeedback G S) ∧
    IsLeast (feedbackSizes G) ordinary ∧ IsLeast (R.readout () () G) independent ∧
    ordinary < independent

abbrev sourceStatement := type_of% (@openProblem2)

private theorem rejected_law : ¬ arena.Law rejected := by
  rintro ⟨_, _, _, _, _, _, h, _⟩
  exact h.1

private theorem zero_mem_bottom :
    0 ∈ independentFeedbackSizes (⊥ : SimpleGraph (Fin 14)) := by
  refine ⟨∅, ⟨?_, ?_⟩, rfl⟩
  · change ((⊥ : SimpleGraph (Fin 14)).induce (((∅ : Finset (Fin 14)) : Set (Fin 14))ᶜ)).IsAcyclic
    rw [induce_bot]
    exact isAcyclic_bot
  · simp

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  obtain ⟨G, ordinary, independent, _, _, _, hmin, hlt⟩ := openProblem2
  refine ⟨(), G, ⊥, ?_⟩
  intro heq
  change independentFeedbackSizes G = independentFeedbackSizes ⊥ at heq
  have hz := hmin.2 (heq ▸ zero_mem_bottom)
  exact (Nat.not_lt_zero ordinary) (hlt.trans_le hz)

def family : Registration arena sourceStatement where
  actual := realize signature (fun _ _ G => independentFeedbackSizes G) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨openProblem2, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, 0, 0, 0, 0, 0}
      (@openProblem2) (Realization signature) Unit Unit where
  unitName := `DabrowskiIndependentFeedback.openProblem2.__information_unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Graph.VertexDeletion.DabrowskiIndependentFeedback.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ G => independentFeedbackSizes G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.VertexDeletion.DabrowskiIndependentFeedback
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "arg", "body", "arg", "arg", "arg",
        "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms registration

end
end Reg.D5.S3.Combinatorics.Graph.VertexDeletion.DabrowskiIndependentFeedback
