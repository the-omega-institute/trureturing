import D5.S3.Combinatorics.Graph.CutComplex.ChandrakarHex
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Finite
import Mathlib.Data.Fintype.Powerset
import Reg.Support.SingleDependentReadout

/-! Source registration for the four-cut shellability of the labelled hexagonal grid. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.CutComplex.ChandrakarHex

open LeanInformationAudit
open _root_.ChandrakarHex (Vertex hex hasCutShelling_four)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)

private def leftFacet : Finset (Fin 6) := {0, 1}
private def rightFacet : Finset (Fin 6) := {2, 3}

/-- Vertices 0 through 3 form a clique. Vertex 4 sees 0 and 1, while vertex 5
sees 2 and 3. Deleting either pair isolates its corresponding vertex. -/
private def obstruction : SimpleGraph (Fin 6) where
  Adj u v := u ≠ v ∧
    ((u < 4 ∧ v < 4) ∨ (u = 4 ∧ v ∈ leftFacet) ∨ (v = 4 ∧ u ∈ leftFacet) ∨
      (u = 5 ∧ v ∈ rightFacet) ∨ (v = 5 ∧ u ∈ rightFacet))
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
    ((u < 4 ∧ v < 4) ∨ (u = 4 ∧ v ∈ leftFacet) ∨ (v = 4 ∧ u ∈ leftFacet) ∨
      (u = 5 ∧ v ∈ rightFacet) ∨ (v = 5 ∧ u ∈ rightFacet))))

private instance (T : Finset (Fin 6)) :
    DecidableRel (obstruction.induce (↑T : Set (Fin 6))).Adj := fun u v =>
  inferInstanceAs (Decidable (obstruction.Adj u.val v.val))

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem disconnected_iff (T : Finset (Fin 6)) :
    (T.card = 4 ∧ ¬ (obstruction.induce (↑T : Set (Fin 6))).Connected) ↔
      T = leftFacetᶜ ∨ T = rightFacetᶜ := by
  revert T
  decide +kernel

private theorem obstruction_faces (F : Finset (Fin 6)) :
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

private theorem obstruction_maximal (F : Finset (Fin 6)) :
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

private theorem obstruction_not_shellable : ¬ HexFour.HasCutShelling obstruction 4 := by
  rintro ⟨n, facets, _, ridge⟩
  have facetCases (i : Fin n) : (facets i).val = leftFacet ∨ (facets i).val = rightFacet :=
    (obstruction_maximal _).mp (facets i).property
  have distinct (i j : Fin n) (hne : i ≠ j) : (facets i).val ≠ (facets j).val :=
    fun h => hne (facets.injective (Subtype.ext h))
  have leftRight : leftFacet ≠ rightFacet := by decide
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

private abbrev shellingSignature : Signature :=
  signature (Σ _ : ℕ, ℕ)
    (fun p => ∀ j : ℕ, SimpleGraph (Vertex p.1 j))
    (fun p => SimpleGraph (Vertex p.1 p.2))

private def actual : Realization shellingSignature :=
  realize shellingSignature (fun _ p build => build p.2) (fun e => nomatch e)

private def intervene (m n : ℕ) (G : SimpleGraph (Vertex m n)) :
    SimpleGraph (Vertex m n) :=
  if sizes : m = 1 ∧ n = 1 then
    by
      obtain ⟨rfl, rfl⟩ := sizes
      exact obstruction
  else G

private def rejected : Realization shellingSignature :=
  realize shellingSignature (fun _ p build => intervene p.1 p.2 (build p.2))
    (fun e => nomatch e)

private abbrev law (R : Realization shellingSignature) : Prop :=
  ∀ {m n : ℕ}, 1 ≤ m → 1 ≤ n →
    HexFour.HasCutShelling (R.readout () ⟨m, n⟩ (hex m)) 4

private abbrev arena : Arena := ⟨shellingSignature, law⟩

private theorem sourceEquivalence : (type_of% (@hasCutShelling_four)) ↔ law actual :=
  Iff.rfl

private theorem rejected_law : ¬ law rejected := by
  intro h
  have shelling := @h 1 1 le_rfl le_rfl
  change HexFour.HasCutShelling obstruction 4 at shelling
  exact obstruction_not_shellable shelling

private theorem dependence : ObservationalDependence shellingSignature actual := by
  intro role
  refine ⟨⟨1, 1⟩, hex 1, fun j => intervene 1 j (hex 1 j), ?_⟩
  change hex 1 1 ≠ obstruction
  intro sameGraph
  apply obstruction_not_shellable
  rw [← sameGraph]
  exact hasCutShelling_four le_rfl le_rfl

def family : Registration arena (type_of% (@hasCutShelling_four)) where
  actual := actual
  bridge := sourceEquivalence
  variation := ⟨sourceEquivalence.mp (@hasCutShelling_four), rejected, rejected_law⟩
  sensitivity := sensitivity law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hasCutShelling_four) (Realization shellingSignature) Unit Unit where
  unitName := `ChandrakarHex.hasCutShelling_four.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.CutComplex.ChandrakarHex.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize shellingSignature (fun _ p build => build p.2)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.CutComplex.ChandrakarHex
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      -- The graph occurrence is `hex m n`, and its function operand is `hex m`.
      path := #["body", "body", "body", "body", "fn", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end

end Reg.D5.S3.Combinatorics.Graph.CutComplex.ChandrakarHex
