import D5.S3.Combinatorics.Graph.CutComplex.FourCutShelling
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fintype.Powerset
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.CutComplex.FourCutShelling

open LeanInformationAudit
open _root_.HexFour (HasCutShelling NoFourCycle hasCutShelling_four_of_maxDegree_le_three)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

universe u
private abbrev TestVertex := ULift.{u} (Fin 6)

private def leftFacet : Finset (TestVertex) := {⟨0⟩, ⟨1⟩}
private def rightFacet : Finset (TestVertex) := {⟨2⟩, ⟨3⟩}

/-- Vertices 0 through 3 form a clique. Vertex 4 sees 0 and 1, while vertex 5
sees 2 and 3. Deleting either pair isolates its corresponding vertex. -/
def obstruction : SimpleGraph (TestVertex) where
  Adj u v := u ≠ v ∧
    ((u.down < 4 ∧ v.down < 4) ∨ (u.down = 4 ∧ v ∈ leftFacet) ∨ (v.down = 4 ∧ u ∈ leftFacet) ∨
      (u.down = 5 ∧ v ∈ rightFacet) ∨ (v.down = 5 ∧ u ∈ rightFacet))
  symm := ⟨by
    intro u v h
    rcases h with ⟨hne, h | h | h | h | h⟩
    · exact ⟨hne.symm, Or.inl ⟨h.2, h.1⟩⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inl h))⟩
    · exact ⟨hne.symm, Or.inr (Or.inl h)⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩
    · exact ⟨hne.symm, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance : DecidableRel obstruction.Adj := fun u v =>
  inferInstanceAs (Decidable (u ≠ v ∧
    ((u.down < 4 ∧ v.down < 4) ∨ (u.down = 4 ∧ v ∈ leftFacet) ∨ (v.down = 4 ∧ u ∈ leftFacet) ∨
      (u.down = 5 ∧ v ∈ rightFacet) ∨ (v.down = 5 ∧ u ∈ rightFacet))))

private instance (T : Finset (TestVertex)) :
    DecidableRel (obstruction.induce (↑T : Set (TestVertex))).Adj := fun u v =>
  inferInstanceAs (Decidable (obstruction.Adj u.val v.val))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem disconnected_iff (T : Finset (TestVertex)) :
    (T.card = 4 ∧ ¬ (obstruction.induce (↑T : Set (TestVertex))).Connected) ↔
      T = leftFacetᶜ ∨ T = rightFacetᶜ := by
  revert T
  decide +kernel

private theorem obstruction_faces (F : Finset (TestVertex)) :
    F ∈ HexFour.cutFaces obstruction 4 ↔ F ⊆ leftFacet ∨ F ⊆ rightFacet := by
  change (∃ T : HexFour.DisconnectedSet obstruction 4, F ⊆ T.valᶜ) ↔ _
  constructor
  · rintro ⟨T, hF⟩
    rcases (disconnected_iff T.val).mp T.property with hT | hT
    · exact Or.inl (by simpa only [hT, compl_compl] using hF)
    · exact Or.inr (by simpa only [hT, compl_compl] using hF)
  · rintro (hF | hF)
    · refine ⟨⟨leftFacetᶜ, (disconnected_iff _).mpr (Or.inl rfl)⟩, ?_⟩
      simpa only [compl_compl] using hF
    · refine ⟨⟨rightFacetᶜ, (disconnected_iff _).mpr (Or.inr rfl)⟩, ?_⟩
      simpa only [compl_compl] using hF

private theorem obstruction_maximal (F : Finset (TestVertex)) :
    Maximal (· ∈ HexFour.cutFaces obstruction 4) F ↔ F = leftFacet ∨ F = rightFacet := by
  have hLeft : leftFacet ∈ HexFour.cutFaces obstruction 4 :=
    (obstruction_faces _).mpr (Or.inl Finset.Subset.rfl)
  have hRight : rightFacet ∈ HexFour.cutFaces obstruction 4 :=
    (obstruction_faces _).mpr (Or.inr Finset.Subset.rfl)
  constructor
  · intro h
    rcases (obstruction_faces F).mp h.1 with hF | hF
    · exact Or.inl (Finset.Subset.antisymm hF (h.2 hLeft hF))
    · exact Or.inr (Finset.Subset.antisymm hF (h.2 hRight hF))
  · rintro (rfl | rfl)
    · refine ⟨hLeft, fun {U} hU hle => ?_⟩
      rcases (obstruction_faces U).mp hU with hU | hU
      · exact hU
      · exact False.elim ((by decide : ¬ leftFacet ⊆ rightFacet) (hle.trans hU))
    · refine ⟨hRight, fun {U} hU hle => ?_⟩
      rcases (obstruction_faces U).mp hU with hU | hU
      · exact False.elim ((by decide : ¬ rightFacet ⊆ leftFacet) (hle.trans hU))
      · exact hU

theorem obstruction_not_shellable : ¬ HexFour.HasCutShelling obstruction.{u} 4 := by
  rintro ⟨n, facets, _, ridge⟩
  have facetCases (i : Fin n) : (facets i).val = leftFacet ∨ (facets i).val = rightFacet :=
    (obstruction_maximal _).mp (facets i).property
  have distinct (i j : Fin n) (hne : i ≠ j) : (facets i).val ≠ (facets j).val :=
    fun h => hne (facets.injective (Subtype.ext h))
  have leftRight : leftFacet.{u} ≠ rightFacet.{u} := by decide
  have emptyIntersection {i j : Fin n} (hne : i ≠ j) :
      (facets i).val ∩ (facets j).val = ∅ := by
    have h := distinct i j hne
    rcases facetCases i with hi | hi <;> rcases facetCases j with hj | hj
    · exact False.elim (h (hi.trans hj.symm))
    · rw [hi, hj]
      decide
    · rw [hi, hj]
      decide
    · exact False.elim (h (hi.trans hj.symm))
  have noRidge {i j : Fin n} (hij : i < j) : False := by
    obtain ⟨l, hlj, w, hw, hridge⟩ := ridge hij
    rw [emptyIntersection hlj.ne] at hridge
    have hCard : (facets j).val.card = 2 := by
      rcases facetCases j with h | h <;> rw [h] <;> decide
    have hSingleton : {w} ⊆ (facets j).val :=
      Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp hw).1
    have hRemaining := Finset.card_sdiff_of_subset hSingleton
    rw [← hridge, Finset.card_empty, hCard, Finset.card_singleton] at hRemaining
    omega
  let i := facets.symm ⟨leftFacet, (obstruction_maximal _).mpr (Or.inl rfl)⟩
  let j := facets.symm ⟨rightFacet, (obstruction_maximal _).mpr (Or.inr rfl)⟩
  have hi : (facets i).val = leftFacet := congrArg Subtype.val (facets.apply_symm_apply _)
  have hj : (facets j).val = rightFacet := congrArg Subtype.val (facets.apply_symm_apply _)
  have hne : i ≠ j := by
    intro heq
    exact leftRight (hi.symm.trans (heq ▸ hj))
  exact (lt_or_gt_of_ne hne).elim noRidge noRidge

noncomputable section

private abbrev graphSignature : Signature.{u + 1, u, 0, u, 0} where
  Params := Type u
  State := SimpleGraph
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ := SimpleGraph
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization graphSignature.{u} :=
  realize graphSignature (fun _ _ G => G) (fun e => nomatch e)

def replacement (V : Type u) (G : SimpleGraph V) : SimpleGraph V :=
  letI := Classical.decEq (Type u)
  if h : V = TestVertex.{u} then h.symm ▸ obstruction.{u} else G

private def rejected : Realization graphSignature.{u} :=
  realize graphSignature (fun _ V G => replacement V G) (fun e => nomatch e)

private abbrev law (R : Realization graphSignature.{u}) : Prop :=
  ∀ {V : Type u} [vertexFintype : Fintype V] [vertexDecEq : DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj], G.maxDegree ≤ 3 →
    NoFourCycle G → @HasCutShelling V (R.readout () V G) 4 vertexFintype vertexDecEq

private abbrev arena : Arena := ⟨graphSignature.{u}, law⟩

private theorem sourceEquivalence :
    (type_of% (@hasCutShelling_four_of_maxDegree_le_three.{u})) ↔ law actual.{u} :=
  Iff.rfl

private theorem rejected_law : ¬ law rejected.{u} := by
  intro h
  let V := TestVertex.{u}
  let G : SimpleGraph V := ⊥
  have hDegree : G.maxDegree ≤ 3 :=
    SimpleGraph.maxDegree_bot_eq_zero.le.trans (by decide)
  have hNoFour : NoFourCycle G := by
    intro w x a b _ _ hAdj _ _ _
    exact hAdj
  have shelling := @h V inferInstance inferInstance G inferInstance hDegree hNoFour
  have replaced : rejected.{u}.readout () V G = obstruction.{u} := by
    change replacement V G = _
    simp [replacement, V]
  rw [replaced] at shelling
  exact obstruction_not_shellable shelling

private theorem dependence : ObservationalDependence graphSignature.{u} actual := by
  intro role
  refine ⟨TestVertex.{u}, (⊥ : SimpleGraph TestVertex.{u}), ⊤, ?_⟩
  change (⊥ : SimpleGraph TestVertex.{u}) ≠ ⊤
  intro same
  have hAdj : (⊤ : SimpleGraph TestVertex.{u}).Adj ⟨0⟩ ⟨1⟩ := by decide
  rw [← same] at hAdj
  exact hAdj

private theorem sensitivity : Sensitivity arena.{u} actual := by
  constructor
  · intro role
    refine ⟨rejected, ?_, ?_, rejected_law⟩
    · intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

def family : Registration arena.{u} (type_of% (@hasCutShelling_four_of_maxDegree_le_three.{u})) where
  actual := actual
  bridge := sourceEquivalence
  variation := ⟨sourceEquivalence.mp (@hasCutShelling_four_of_maxDegree_le_three.{u}),
    rejected, rejected_law⟩
  sensitivity := sensitivity
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hasCutShelling_four_of_maxDegree_le_three.{u}) (Realization graphSignature.{u}) Unit Unit where
  unitName := `HexFour.hasCutShelling_four_of_maxDegree_le_three.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CutComplex.FourCutShelling.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize graphSignature (fun _ _ G => G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CutComplex.FourCutShelling
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "fn", "fn", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end

end Reg.D5.S3.Combinatorics.Graph.CutComplex.FourCutShelling
