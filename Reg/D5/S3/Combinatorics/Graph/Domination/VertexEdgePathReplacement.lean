import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Combinatorics.Graph.Domination.VertexEdgePathReplacement
import Mathlib.Combinatorics.SimpleGraph.Hasse

/-! Source-bound registrations of the replacement set and the well-ve-covered predicate. -/

set_option autoImplicit false

noncomputable section

open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.Domination.VertexEdgePathReplacement

namespace Reg.D5.S3.Combinatorics.Graph.Domination.VertexEdgePathReplacement

universe u

private abbrev pattern : Finset (Fin 13) := {0, 3, 6, 9, 12}

private abbrev labels : Fin 13 ↪ ULift.{u} (Fin 13) :=
  (Equiv.ulift.symm : Fin 13 ≃ ULift.{u} (Fin 13)).toEmbedding

private abbrev line : SimpleGraph (ULift.{u} (Fin 13)) :=
  (SimpleGraph.pathGraph 13).comap ULift.down

private theorem line_adj (i j : Fin 13) :
    line.{u}.Adj (labels i) (labels j) ↔ i.val + 1 = j.val ∨ j.val + 1 = i.val :=
  SimpleGraph.pathGraph_adj

private theorem line_path : IsDegreeTwoPath line.{u} labels := by
  refine ⟨fun i j h => (line_adj.{u} i j).mpr (Or.inl h), ?_⟩
  rintro i ⟨j⟩ _ _ h
  exact ⟨j, rfl, ((line_adj.{u} i j).mp h).symm⟩

private theorem line_selected (i : Fin 13) : labels.{u} i ∈ pattern.map labels ↔ i ∈ pattern :=
  Finset.mem_map' _

private theorem line_efficient : EfficientDominating line.{u} (pattern.map labels) := by
  have fibers : ∀ i : Fin 13, ∃ j : Fin 13,
      (j ∈ pattern ∧ (j = i ∨ i.val + 1 = j.val ∨ j.val + 1 = i.val)) ∧
      ∀ k : Fin 13, k ∈ pattern ∧ (k = i ∨ i.val + 1 = k.val ∨ k.val + 1 = i.val) → k = j := by
    decide
  rintro ⟨i⟩
  obtain ⟨j, hj, hj'⟩ := fibers i
  refine ⟨labels j, ⟨(line_selected j).mpr hj.1, ?_⟩, ?_⟩
  · exact hj.2.imp (congrArg labels) (line_adj.{u} i j).mpr
  · rintro ⟨k⟩ ⟨hk, hclosed⟩
    exact congrArg labels (hj' k ⟨(line_selected k).mp hk,
      hclosed.imp (congrArg ULift.down) (line_adj.{u} i k).mp⟩)

private theorem line_incident : ∀ x ∈ pattern.map labels, ∃ y, line.{u}.Adj x y := by
  have neighbors : ∀ i : Fin 13, ∃ j : Fin 13, i.val + 1 = j.val ∨ j.val + 1 = i.val := by
    decide
  rintro ⟨i⟩ _
  obtain ⟨j, hj⟩ := neighbors i
  exact ⟨labels j, (line_adj.{u} i j).mpr hj⟩

private abbrev ReplacementParameters := Σ V : Type u, Fin 13 ↪ V

private abbrev replacementSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature ReplacementParameters.{u}
    (fun p => Finset p.1) (fun p => Finset p.1)

private def actualReplacement : Realization replacementSignature.{u} :=
  realize replacementSignature (fun _ p D => replacement D p.2) (fun e => nomatch e)

private def emptyReplacement : Realization replacementSignature.{u} :=
  realize replacementSignature (fun _ _ _ => ∅) (fun e => nomatch e)

private abbrev replacementArena : Arena where
  signature := replacementSignature.{u}
  Law R := ∀ {V : Type u} {G : SimpleGraph V} {D : Finset V} {p : Fin 13 ↪ V},
    EfficientDominating G D → IsDegreeTwoPath G p →
    (∀ i : Fin 13, p i ∈ D ↔ i ∈ pattern) →
    G.IsIndepSet (replacement D p : Set V) ∧ VEDominating G (R.readout () ⟨V, p⟩ D) ∧
      (replacement D p).card = D.card - 1

private theorem emptyReplacement_rejected : ¬ replacementArena.{u}.Law emptyReplacement := by
  intro h
  obtain ⟨d, hd, _⟩ :=
    (h line_efficient line_path line_selected).2.1 ((line_adj.{u} 0 1).mpr (Or.inl rfl))
  exact Finset.notMem_empty d hd

def replacementFamily :
    Registration replacementArena.{u} (type_of% @replacement_independent_ve_dominating.{u}) where
  actual := actualReplacement
  bridge := Iff.rfl
  variation := ⟨@replacement_independent_ve_dominating.{u}, emptyReplacement,
    emptyReplacement_rejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity replacementArena.Law
    actualReplacement emptyReplacement emptyReplacement_rejected
  dependence := by
    intro role
    cases role
    refine ⟨⟨ULift.{u} (Fin 13), labels⟩, ∅, pattern.map labels, ?_⟩
    change replacement ∅ labels ≠ replacement (pattern.map labels) labels
    intro h
    have witness : labels.{u} 0 ∈ replacement (pattern.map labels) labels := by
      classical
      simp only [replacement, Finset.mem_union, Finset.mem_sdiff, Finset.mem_map']
      exact Or.inl ⟨by decide, by decide⟩
    rw [← h] at witness
    classical
    simp only [replacement, Finset.mem_union, Finset.mem_sdiff, Finset.mem_map',
      Finset.notMem_empty, false_and, false_or] at witness
    exact (by decide : (0 : Fin 13) ∉ ({4, 8} : Finset (Fin 13))) witness

def replacementAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@replacement_independent_ve_dominating.{u}) (Realization replacementSignature.{u}) Unit Unit where
  unitName := .str ``replacement_independent_ve_dominating "__information_unit"
  realizationName := ``replacementFamily
  realizationSource := none
  generated := false
  arena := .source ⟨replacementArena.{u}⟩
  objectArena := .source ⟨replacementArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source replacementArena.{u} ⟨replacementFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize replacementSignature.{u} (fun _ p D => replacement D p.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Domination.VertexEdgePathReplacement
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev coveredSignature : Signature :=
  Reg.Support.UniverseSingleReadout.signature (Type u) SimpleGraph (fun _ => Bool)

private def actualCovered : Realization coveredSignature.{u} :=
  realize coveredSignature
    (fun _ _ G => @decide (WellVECovered G) (Classical.propDecidable _)) (fun e => nomatch e)

private def alwaysCovered : Realization coveredSignature.{u} :=
  realize coveredSignature (fun _ _ _ => true) (fun e => nomatch e)

private abbrev coveredArena : Arena where
  signature := coveredSignature.{u}
  Law R := ∀ {V : Type u} {G : SimpleGraph V} {D : Finset V} {p : Fin 13 ↪ V},
    EfficientDominating G D → IsDegreeTwoPath G p →
    (∀ i : Fin 13, p i ∈ D ↔ i ∈ pattern) →
    (∀ x ∈ D, ∃ y, G.Adj x y) → ¬ (R.readout () V G = true)

private theorem alwaysCovered_rejected : ¬ coveredArena.{u}.Law alwaysCovered := by
  intro h
  exact h line_efficient line_path line_selected line_incident rfl

private theorem emptyGraph_covered (V : Type u) : WellVECovered (⊥ : SimpleGraph V) := by
  have empty_dominates : VEDominating (⊥ : SimpleGraph V) ∅ := fun {_ _} h => h.elim
  have minimal_is_empty {D : Finset V} (h : MinimalIndependentVE (⊥ : SimpleGraph V) D) :
      D = ∅ := Finset.eq_empty_of_forall_notMem fun v hv => Finset.notMem_empty v
        (h.2.2 empty_dominates (Finset.empty_subset D) hv)
  intro D E hD hE
  rw [minimal_is_empty hD, minimal_is_empty hE]

def coveredFamily : Registration coveredArena.{u}
    (type_of% @not_wellVECovered_of_degreeTwoPath.{u}) where
  actual := actualCovered
  bridge := by
    change (type_of% @not_wellVECovered_of_degreeTwoPath.{u}) ↔
      (∀ {V : Type u} {G : SimpleGraph V} {D : Finset V} {p : Fin 13 ↪ V},
        EfficientDominating G D → IsDegreeTwoPath G p →
        (∀ i : Fin 13, p i ∈ D ↔ i ∈ pattern) →
        (∀ x ∈ D, ∃ y, G.Adj x y) →
        ¬ (@decide (WellVECovered G) (Classical.propDecidable _) = true))
    simp only [decide_eq_true_eq]
  variation := ⟨by
    classical
    intro V G D p hD hp hs hi hb
    exact not_wellVECovered_of_degreeTwoPath hD hp hs hi (of_decide_eq_true hb),
    alwaysCovered, alwaysCovered_rejected⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity coveredArena.Law
    actualCovered alwaysCovered alwaysCovered_rejected
  dependence := by
    classical
    intro role
    cases role
    refine ⟨ULift.{u} (Fin 13), ⊥, line, ?_⟩
    change @decide (WellVECovered (⊥ : SimpleGraph (ULift.{u} (Fin 13)))) (Classical.propDecidable _) ≠
      @decide (WellVECovered line.{u}) (Classical.propDecidable _)
    rw [decide_eq_true (emptyGraph_covered _), decide_eq_false
      (not_wellVECovered_of_degreeTwoPath line_efficient line_path line_selected line_incident)]
    decide

def coveredAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@not_wellVECovered_of_degreeTwoPath.{u}) (Realization coveredSignature.{u}) Unit Unit where
  unitName := .str ``not_wellVECovered_of_degreeTwoPath "__information_unit"
  realizationName := ``coveredFamily
  realizationSource := none
  generated := false
  arena := .source ⟨coveredArena.{u}⟩
  objectArena := .source ⟨coveredArena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source coveredArena.{u} ⟨coveredFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize coveredSignature.{u}
    (fun _ _ G => @decide (WellVECovered G) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Domination.VertexEdgePathReplacement
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Domination.VertexEdgePathReplacement
