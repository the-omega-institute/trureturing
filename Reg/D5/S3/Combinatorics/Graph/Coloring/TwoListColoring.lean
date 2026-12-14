import D5.S3.Combinatorics.Graph.Coloring.TwoListColoring
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The support bound uses the number of selected triangles in the surplus hypothesis. -/

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.TwoListColoring

open LeanInformationAudit
open _root_.D5.S3.Combinatorics.Graph.Coloring.TwoListColoring
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false

universe u
noncomputable section

private abbrev signature : Signature where
  Params := Type u
  State V := Finset (Finset V)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature.{u} :=
  realize signature (fun _ _ F => F.card)
    (fun e => nomatch e)

private def constantCount : Realization signature.{u} :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := open Classical in
    ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V},
      G.cliqueNum ≤ 3 → ¬ (SimpleGraph.cycleGraph 4).IsIndContained G →
      ¬ ((⊤ : SimpleGraph (Fin 4)) \ SimpleGraph.edge 0 1).IsIndContained G →
      ∀ {F : Finset (Finset V)}, F ⊆ G.cliqueFinset 3 →
        (support F).card < R.readout () V F → 34 ≤ (support F).card

private theorem rejectsConstantCount : ¬ arena.{u}.Law constantCount.{u} := by
  intro h
  let G : SimpleGraph (ULift.{u} (Fin 3)) := ⊤
  have hclique : G.cliqueNum ≤ 3 := by
    simp [G, SimpleGraph.cliqueNum_top, Nat.card_eq_fintype_card]
  have hnoCopy (H : SimpleGraph (Fin 4)) : ¬ H.IsIndContained G := by
    rintro ⟨f⟩
    simpa using Fintype.card_le_of_injective f f.injective
  have h := h hclique (hnoCopy _) (hnoCopy _) (F := ∅) (Finset.empty_subset _)
    (by simp [support, constantCount, realize])
  simp [support] at h

def triangleCountEvidence : Registration arena.{u}
    (type_of% @triangleSurplus_support_card_ge_thirtyFour.{u}) where
  actual := actual
  bridge := by rfl
  variation := ⟨by simpa only [arena, actual, realize, decide_eq_true_eq] using
    @triangleSurplus_support_card_ge_thirtyFour.{u}, constantCount, rejectsConstantCount⟩
  sensitivity := ⟨fun i =>
    ⟨constantCount, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl,
      rejectsConstantCount⟩, fun e => nomatch e⟩
  dependence := by
    intro i
    let v : ULift.{u} Unit := ⟨()⟩
    refine ⟨ULift.{u} Unit, ∅, {{v}}, ?_⟩
    simp [actual, realize]

def triangleCountRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@triangleSurplus_support_card_ge_thirtyFour.{u}) (Realization signature.{u}) Unit Unit where
  unitName :=
    `Reg.D5.S3.Combinatorics.Graph.Coloring.TwoListColoring.triangleCountUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.TwoListColoring.triangleCountEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u} ⟨triangleCountEvidence.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature.{u}
    (fun _ _ F => F.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.TwoListColoring
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "domain", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace ListSize

open Finset

universe v c

private abbrev listSizeSignature : Signature where
  Params := Type c
  State C := Finset C
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actualSize : Realization listSizeSignature.{c} :=
  realize listSizeSignature (fun _ _ P => P.card) (fun e => nomatch e)

private def constantTwo : Realization listSizeSignature.{c} :=
  realize listSizeSignature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev representativesArena : Arena where
  signature := listSizeSignature.{c}
  Law R :=
    ∀ {V : Type v} {C : Type c} [DecidableEq C] (edges : Finset (Finset V))
      (lists : V → Finset C), (∀ v, R.readout () C (lists v) = 2) →
        ∀ (rep : ↥edges → V), Function.Injective rep → (∀ e, rep e ∈ e.val) →
          (ListColorable edges lists ↔ ∀ P, ∃ b : V → Bool,
            Nonmonochromatic (listLayer edges lists P) b)

private abbrev surplusArena : Arena where
  signature := listSizeSignature.{c}
  Law R :=
    ∀ {V : Type v} {C : Type c} [DecidableEq C] [DecidableEq V] (edges : Finset (Finset V))
      (lists : V → Finset C), (∀ v, R.readout () C (lists v) = 2) →
        (ListColorable edges lists ↔
          (∀ P, ∃ b : V → Bool, Nonmonochromatic (listLayer edges lists P) b) ∧
            ∀ F ⊆ edges, StrictSurplus F → ListColorable F lists)

private abbrev StarVertex := ULift.{v} (Fin 3)
private abbrev StarColor := ULift.{c} Bool
private def center : StarVertex.{v} := ⟨0⟩
private def firstLeaf : StarVertex.{v} := ⟨1⟩
private def secondLeaf : StarVertex.{v} := ⟨2⟩
private def leftEdge : Finset StarVertex.{v} := {center, firstLeaf}
private def rightEdge : Finset StarVertex.{v} := {center, secondLeaf}
private def star : Finset (Finset StarVertex.{v}) := {leftEdge, rightEdge}

private def starLists (a : StarVertex.{v}) : Finset StarColor.{c} :=
  if a = center then {⟨false⟩, ⟨true⟩} else {⟨decide (a = secondLeaf)⟩}

private theorem star_uncolorable : ¬ ListColorable star.{v} starLists.{v, c} := by
  rintro ⟨color, hmem, hgood⟩
  have hleft : color firstLeaf = ⟨false⟩ := by
    simpa [starLists, show firstLeaf.{v} ≠ center by decide,
      show firstLeaf.{v} ≠ secondLeaf by decide] using hmem firstLeaf
  have hright : color secondLeaf = ⟨true⟩ := by
    simpa [starLists, show secondLeaf.{v} ≠ center by decide] using hmem secondLeaf
  have different (a b : StarVertex.{v}) (hgood : Nonmonochromatic {{a, b}} color) :
      color a ≠ color b := by
    intro he
    obtain ⟨x, hx, y, hy, hxy⟩ := hgood {a, b} (mem_singleton_self _)
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp_all
  have hl := different center firstLeaf fun e he =>
    hgood e ((mem_singleton.mp he).symm ▸ mem_insert_self leftEdge {rightEdge})
  have hr := different center secondLeaf fun e he =>
    hgood e ((mem_singleton.mp he).symm ▸ mem_insert_of_mem (mem_singleton_self rightEdge))
  have hc : color center ∈ ({⟨false⟩, ⟨true⟩} : Finset StarColor.{c}) := by
    simpa only [starLists, ite_eq_left rfl, ite_true] using hmem center
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  exact hc.elim (fun h => hl (h.trans hleft.symm)) (fun h => hr (h.trans hright.symm))

private theorem star_layers (P : Finset StarColor.{c}) :
    ∃ b : StarVertex.{v} → Bool, Nonmonochromatic (listLayer star starLists P) b := by
  refine ⟨fun _ => false, fun e he => ?_⟩
  simp only [listLayer, Finset.mem_filter] at he
  obtain ⟨he, hP⟩ := he
  have hcard (x : StarVertex.{v}) (hc : center ∈ e) (hx : x ∈ e) (hn : x ≠ center) :
      False := by
    have h := congrArg Finset.card ((hP center hc).trans (hP x hx).symm)
    simp [starLists, hn, show (⟨false⟩ : StarColor.{c}) ≠ ⟨true⟩ by decide] at h
  rcases Finset.mem_insert.mp he with rfl | he
  · exact (hcard firstLeaf (by decide) (by decide) (by decide)).elim
  · rw [Finset.mem_singleton.mp he] at hcard
    exact (hcard secondLeaf (by decide) (by decide) (by decide)).elim

private def starRep (e : ↥star.{v}) : StarVertex.{v} :=
  if e.val = leftEdge then firstLeaf else secondLeaf

private theorem starRep_injective : Function.Injective starRep.{v} := by
  rintro ⟨e, he⟩ ⟨f, hf⟩
  rcases Finset.mem_insert.mp he with rfl | he
  · rcases Finset.mem_insert.mp hf with rfl | hf
    · simp
    · cases Finset.mem_singleton.mp hf
      intro h
      have : firstLeaf.{v} ≠ secondLeaf := by decide
      exact (this (by simpa [starRep, show rightEdge.{v} ≠ leftEdge by decide] using h)).elim
  · cases Finset.mem_singleton.mp he
    rcases Finset.mem_insert.mp hf with rfl | hf
    · intro h
      have : secondLeaf.{v} ≠ firstLeaf := by decide
      exact (this (by simpa [starRep, show rightEdge.{v} ≠ leftEdge by decide] using h)).elim
    · cases Finset.mem_singleton.mp hf
      simp

private theorem starRep_belongs (e : ↥star.{v}) : starRep e ∈ e.val := by
  obtain ⟨e, he⟩ := e
  rcases Finset.mem_insert.mp he with rfl | he
  · simpa only [starRep, ite_eq_left rfl, ite_true] using (show firstLeaf.{v} ∈ leftEdge by decide)
  · cases Finset.mem_singleton.mp he
    simpa only [starRep, ite_eq_right (show rightEdge.{v} ≠ leftEdge by decide)]
      using (show secondLeaf.{v} ∈ rightEdge by decide)

private theorem star_surplus (F : Finset (Finset StarVertex.{v})) (hF : F ⊆ star)
    (hstrict : StrictSurplus F) : ListColorable F starLists.{v, c} := by
  have hE : F = ∅ := by
    by_contra hne
    have h := hstrict ∅ (Finset.empty_ssubset.mpr (Finset.nonempty_iff_ne_empty.mpr hne))
    have hexcess : (support F).card < F.card := by simpa [support] using h
    let rep (e : ↥F) := starRep ⟨e.val, hF e.property⟩
    have hinj : Function.Injective rep := fun a b hab =>
      Subtype.ext (congrArg (fun e : ↥star.{v} => e.val) (starRep_injective hab))
    let f : ↥F → ↥(support F) := fun e =>
      ⟨rep e, Finset.mem_biUnion.mpr ⟨e.val, e.property, starRep_belongs ⟨e.val, hF e.property⟩⟩⟩
    have hc := Fintype.card_le_of_injective f (fun a b h => hinj (congrArg Subtype.val h))
    simp only [Fintype.card_coe] at hc
    exact (not_lt_of_ge hc) hexcess
  subst F
  exact ⟨fun a => if a = center then ⟨false⟩ else ⟨decide (a = secondLeaf)⟩,
    fun a => by by_cases h : a = center <;> simp [starLists, h], by simp [Nonmonochromatic]⟩

private theorem rejectsRepresentatives : ¬ representativesArena.{v, c}.Law constantTwo.{c} := by
  intro h
  exact star_uncolorable.{v, c}
    ((h star starLists (fun _ => rfl) starRep starRep_injective starRep_belongs).mpr star_layers)

private theorem rejectsSurplus : ¬ surplusArena.{v, c}.Law constantTwo.{c} := by
  intro h
  exact star_uncolorable.{v, c} ((h star starLists (fun _ => rfl)).mpr ⟨star_layers, star_surplus⟩)

private theorem actualSize_depends (i : listSizeSignature.{c}.Role) :
    ∃ (C : Type c) (P Q : Finset C), actualSize.{c}.readout i C P ≠ actualSize.{c}.readout i C Q :=
  ⟨ULift.{c} Unit, ∅, {⟨()⟩}, by simp [actualSize, realize]⟩

def representativesEvidence : Registration representativesArena.{v, c}
    (type_of% @listColorable_iff_layers.{v, c}) where
  actual := actualSize
  bridge := by rfl
  variation := ⟨@listColorable_iff_layers.{v, c}, constantTwo, rejectsRepresentatives⟩
  sensitivity := ⟨fun i =>
    ⟨constantTwo, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejectsRepresentatives⟩,
    fun e => nomatch e⟩
  dependence := actualSize_depends

def listSurplusEvidence : Registration surplusArena.{v, c}
    (type_of% @listColorable_iff_layers_and_strictSurplus.{v, c}) where
  actual := actualSize
  bridge := by rfl
  variation := ⟨@listColorable_iff_layers_and_strictSurplus.{v, c}, constantTwo, rejectsSurplus⟩
  sensitivity := ⟨fun i =>
    ⟨constantTwo, fun j hj => (hj (Subsingleton.elim j i)).elim, rfl, rejectsSurplus⟩,
    fun e => nomatch e⟩
  dependence := actualSize_depends

def representativesRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@listColorable_iff_layers.{v, c})
    (Realization listSizeSignature.{c}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Coloring.TwoListColoring.ListSize.representativesUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.TwoListColoring.ListSize.representativesEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨representativesArena.{v, c}⟩
  objectArena := .source ⟨representativesArena.{v, c}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source representativesArena.{v, c} ⟨representativesEvidence.{v, c}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize listSizeSignature (fun _ _ P => P.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.TwoListColoring
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "domain", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def listSurplusRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@listColorable_iff_layers_and_strictSurplus.{v, c})
    (Realization listSizeSignature.{c}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Coloring.TwoListColoring.ListSize.listSurplusUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.TwoListColoring.ListSize.listSurplusEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨surplusArena.{v, c}⟩
  objectArena := .source ⟨surplusArena.{v, c}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source surplusArena.{v, c} ⟨listSurplusEvidence.{v, c}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize listSizeSignature (fun _ _ P => P.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.TwoListColoring
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "domain", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ListSize

end
end Reg.D5.S3.Combinatorics.Graph.Coloring.TwoListColoring
