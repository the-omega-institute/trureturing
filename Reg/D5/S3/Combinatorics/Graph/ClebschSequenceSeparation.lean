import D5.S3.Combinatorics.Graph.ClebschSequenceSeparation
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The D₃ readout on the finite graph in Conjecture 5.3. -/

namespace Reg.D5.S3.Combinatorics.Graph.ClebschSequenceSeparation

open _root_.D5.S3.Combinatorics.Graph.ClebschSequenceSeparation
  (HasD luczak_polcyn_reiher_conjecture_5_3)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open scoped Classical

noncomputable section

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => SimpleGraph (Fin 16)) (fun _ => Bool)

private def actual : Realization signature :=
  realize signature (fun _ _ G => decide (HasD G 3)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev law (R : Realization signature) : Prop :=
  ∃ G : SimpleGraph (Fin 16),
    Maximal (fun H : SimpleGraph (Fin 16) => H.CliqueFree 3) G ∧
      R.readout () () G = true ∧ ¬ HasD G 4

private abbrev arena : Arena := ⟨signature, law⟩

private theorem bridge : (type_of% luczak_polcyn_reiher_conjecture_5_3) ↔ law actual := by
  simp only [law, actual, realize, decide_eq_true_eq]

private theorem rejected_law : ¬ law rejected := by
  rintro ⟨G, _, h, _⟩
  cases h

private theorem bot_fails : ¬ HasD (⊥ : SimpleGraph (Fin 16)) 3 := by
  intro h
  obtain ⟨y, hy⟩ := h 1 (by decide) (by decide) (fun _ => 0)
  simp at hy

def family : Registration arena (type_of% luczak_polcyn_reiher_conjecture_5_3) where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp luczak_polcyn_reiher_conjecture_5_3, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity law actual rejected rejected_law
  dependence := by
    intro i
    cases i
    obtain ⟨G, _, hG, _⟩ := luczak_polcyn_reiher_conjecture_5_3
    refine ⟨(), G, ⊥, ?_⟩
    change decide (HasD G 3) ≠ decide (HasD (⊥ : SimpleGraph (Fin 16)) 3)
    simp [hG, bot_fails]

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
    luczak_polcyn_reiher_conjecture_5_3 (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Combinatorics.Graph.ClebschSequenceSeparation.luczak_polcyn_reiher_conjecture_5_3.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.ClebschSequenceSeparation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ G => decide (HasD G 3)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.ClebschSequenceSeparation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.ClebschSequenceSeparation
