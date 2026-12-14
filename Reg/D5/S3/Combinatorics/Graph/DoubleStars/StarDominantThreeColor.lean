import D5.S3.Combinatorics.Graph.DoubleStars.StarDominantThreeColor
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The family distinguishes colorings by ordinary double-star avoidance. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.DoubleStars.StarDominantThreeColor

open _root_.D5.S3.Combinatorics.Graph.DoubleStars
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit SimpleGraph

private abbrev ColoredHost (a : Nat) := TopEdgeLabeling (Fin (3 * a + 5)) (Fin 3)

private abbrev avoidanceSignature : Signature :=
  signature Nat ColoredHost (fun _ => Prop)

private def actual : Realization avoidanceSignature :=
  realize avoidanceSignature (fun _ a χ =>
    ∀ (c : Fin 3) (f : (Bool ⊕ (Fin a ⊕ Fin (2 * a + 2))) ↪ Fin (3 * a + 5)),
      ¬ (starDominantDoubleStar a).map f ≤ (χ.labelGraph c)ᶜ) (fun e => nomatch e)

private def rejected : Realization avoidanceSignature :=
  realize avoidanceSignature (fun _ _ _ => False) (fun e => nomatch e)

private def familyArena : Arena where
  signature := avoidanceSignature
  Law R := ∀ a : Nat, 4 ≤ a →
    IsLeast {n | StarForces (2 * a + 2 + 1) n} (3 * a + 5) ∧
    a + (2 * a + 2) + 2 < 3 * a + 5 ∧ ∃ χ, R.readout () a χ

private theorem rejected_fails : ¬ familyArena.Law rejected := by
  intro h
  obtain ⟨_, hfalse⟩ := (h 4 le_rfl).2.2
  exact hfalse

private def constantColoring : ColoredHost 4 := fun _ => 0

private theorem constant_has_copy :
    ∃ f : (Bool ⊕ (Fin 4 ⊕ Fin (2 * 4 + 2))) ↪ Fin (3 * 4 + 5),
      (starDominantDoubleStar 4).map f ≤ (constantColoring.labelGraph 1)ᶜ := by
  have hcard : Fintype.card (Bool ⊕ (Fin 4 ⊕ Fin (2 * 4 + 2))) ≤ 3 * 4 + 5 := by simp
  let f := (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb hcard)
  refine ⟨f, map_le_iff_le_comap.mpr ?_⟩
  intro u v huv
  exact (SimpleGraph.compl_adj _ _ _).mpr ⟨f.injective.ne huv.ne, by
    simp [TopEdgeLabeling.labelGraph_adj, constantColoring, EdgeLabeling.get]⟩

private theorem dependence : ObservationalDependence avoidanceSignature actual := by
  intro _
  obtain ⟨χ, hχ⟩ := (star_dominant_counterexamples 4 le_rfl).2.2
  obtain ⟨f, hf⟩ := constant_has_copy
  refine ⟨4, χ, constantColoring, fun h => ?_⟩
  have hex : ∀ (c : Fin 3) (g : (Bool ⊕ (Fin 4 ⊕ Fin 10)) ↪ Fin 17),
      ¬ (starDominantDoubleStar 4).map g ≤ (constantColoring.labelGraph c)ᶜ :=
    Eq.mp h hχ
  exact hex 1 f hf

def avoidanceFamily : Registration familyArena (type_of% star_dominant_counterexamples) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨star_dominant_counterexamples, rejected, rejected_fails⟩
  sensitivity := sensitivity familyArena.Law actual rejected rejected_fails
  dependence := dependence

def avoidanceRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    star_dominant_counterexamples (Realization avoidanceSignature) Nat Unit where
  unitName := Lean.Name.str ``star_dominant_counterexamples "__information_unit"
  realizationName := ``avoidanceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨familyArena⟩
  objectArena := .source ⟨familyArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source familyArena ⟨avoidanceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize avoidanceSignature (fun _ a χ =>
    ∀ (c : Fin 3) (f : (Bool ⊕ (Fin a ⊕ Fin (2 * a + 2))) ↪ Fin (3 * a + 5)),
      ¬ (starDominantDoubleStar a).map f ≤ (χ.labelGraph c)ᶜ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.DoubleStars.StarDominantThreeColor
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg", "arg", "arg", "body"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.DoubleStars.StarDominantThreeColor
