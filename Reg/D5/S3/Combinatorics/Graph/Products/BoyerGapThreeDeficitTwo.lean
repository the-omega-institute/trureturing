import D5.S3.Combinatorics.Graph.Products.BoyerGapThreeDeficitTwo
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Algebra.BigOperators.Fin

/-! Vertex degree as a dependent observation on the original finite-graph domain. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Products.BoyerGapThreeDeficitTwo

open _root_.D5.S3.Combinatorics.Graph.Products.BoyerGapThreeDeficitTwo (result)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Finset SimpleGraph

universe u

private abbrev signature : Signature where
  Params := Σ V : Type u, Σ _ : Fintype V, SimpleGraph V
  State p := p.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

open scoped Classical in
private noncomputable def actual : Realization signature.{u} :=
  realize signature (fun _ p v =>
    letI := p.2.1
    p.2.2.degree v) (fun e => nomatch e)

private def alwaysTwo : Realization signature.{u} :=
  realize signature (fun _ _ _ => 2) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature.{u}
  Law R := ∀ {V : Type u} [F : Fintype V] (G : SimpleGraph V) (a₁ a₂ : ℕ),
    4 ≤ a₁ → a₂ = a₁ + 3 → Fintype.card V = a₂ + 2 →
    (∀ I : Finset V, Maximal (fun T : Finset V => G.IsIndepSet (T : Set V)) I → a₁ ≤ I.card) →
    (∀ S : Finset V, Maximal (fun T : Finset V =>
      (G.induce (T : Set V)).Colorable 2) S → S.card = a₂) →
    ∃ v, R.readout () ⟨V, F, G⟩ v ≤ 1

private abbrev Model := ULift.{u} (Fin 9)

private def group (v : Model.{u}) : Fin 4 :=
  if v.down.val < 4 then 0 else if v.down.val < 6 then 1 else if v.down.val < 8 then 2 else 3

private def clusterGraph : SimpleGraph (Model.{u}) where
  Adj x y := group x = group y ∧ x ≠ y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.2 rfl⟩

private def fiber (S : Finset (Model.{u})) (i : Fin 4) : Finset (Model.{u}) :=
  S.filter (fun x => group x = i)

private theorem colorable_iff_fiber_card (S : Finset (Model.{u})) (k : ℕ) :
    (clusterGraph.induce (S : Set (Model.{u}))).Colorable k ↔ ∀ i, (fiber S i).card ≤ k := by
  classical
  constructor
  · intro h i
    let includeFiber (x : fiber S i) : (S : Set (Model.{u})) :=
      ⟨x.val, (mem_filter.mp x.property).1⟩
    have hadj : Pairwise (fun x y =>
        (clusterGraph.induce (S : Set (Model.{u}))).Adj (includeFiber x) (includeFiber y)) := by
      intro x y hxy
      exact ⟨(mem_filter.mp x.property).2.trans (mem_filter.mp y.property).2.symm,
        fun h => hxy (Subtype.ext h)⟩
    simpa only [Nat.card_eq_fintype_card, Fintype.card_coe] using
      h.card_le_of_pairwise_adj includeFiber hadj
  · intro h
    let index (i : Fin 4) : fiber S i ↪ Fin k :=
      (Fintype.equivFin (fiber S i)).toEmbedding.trans
        (Fin.castLEEmb (by simpa only [Fintype.card_coe] using h i))
    refine ⟨Coloring.mk (fun x => index (group x.val) ⟨x.val, mem_filter.mpr ⟨x.property, rfl⟩⟩) ?_⟩
    rintro ⟨x, hx⟩ ⟨y, hy⟩ hxy
    obtain ⟨heq, hne⟩ : group x = group y ∧ x ≠ y := hxy
    have sameVertex {i j : Fin 4} (hij : i = j) (a : fiber S i) (b : fiber S j)
        (hc : index i a = index j b) : a.val = b.val := by
      subst j
      exact congrArg Subtype.val ((index i).injective hc)
    exact fun hc => hne (sameVertex heq _ _ hc)

private theorem maximal_colorable_card (k : ℕ) (S : Finset (Model.{u}))
    (hS : Maximal (fun T : Finset (Model.{u}) =>
      (clusterGraph.induce (T : Set (Model.{u}))).Colorable k) S) :
    S.card = min k 4 + min k 2 + min k 2 + min k 1 := by
  have hfiber (i : Fin 4) : (fiber S i).card = min k (fiber univ i).card := by
    have hs : fiber S i ⊆ fiber univ i := fun x hx =>
      mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hx).2⟩
    have bounds := (colorable_iff_fiber_card S k).mp hS.1
    apply le_antisymm (le_min (bounds i) (card_le_card hs))
    by_contra! hlt
    have hmiss : (fiber S i).card < (fiber univ i).card := lt_of_lt_of_le hlt (min_le_right _ _)
    obtain ⟨v, hv⟩ := sdiff_nonempty_of_card_lt_card hmiss
    obtain ⟨hvFull, hvMissing⟩ := mem_sdiff.mp hv
    have hvi := (mem_filter.mp hvFull).2
    have hvS : v ∉ S := fun h => hvMissing (mem_filter.mpr ⟨h, hvi⟩)
    have hadd : (clusterGraph.induce (↑(insert v S) : Set (Model.{u}))).Colorable k := by
      apply (colorable_iff_fiber_card _ k).mpr
      intro j
      by_cases hj : j = i
      · subst j
        rw [fiber, filter_insert, ite_eq_left hvi]
        change (insert v (fiber S i)).card ≤ k
        rw [card_insert_of_notMem hvMissing]
        exact lt_of_lt_of_le hlt (min_le_left _ _)
      · have hne : group v ≠ j := fun h => hj (h.symm.trans hvi)
        rw [fiber, filter_insert, ite_eq_right hne]
        exact bounds j
    exact hvS (hS.2 hadd (subset_insert _ _) (mem_insert_self _ _))
  have hcover : (univ : Finset (Fin 4)).biUnion (fiber S) = S := by
    ext x
    simp only [mem_biUnion, mem_univ, true_and, fiber, mem_filter]
    exact ⟨fun ⟨_, hx, _⟩ => hx, fun hx => ⟨group x, hx, rfl⟩⟩
  have hd : ((univ : Finset (Fin 4)) : Set (Fin 4)).PairwiseDisjoint (fiber S) := by
    intro i _ j _ hij
    exact Finset.disjoint_left.mpr fun _ hi hj =>
      hij ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  rw [← hcover, card_biUnion hd]
  have h0 : (fiber (univ : Finset Model.{u}) 0).card = 4 := by decide
  have h1 : (fiber (univ : Finset Model.{u}) 1).card = 2 := by decide
  have h2 : (fiber (univ : Finset Model.{u}) 2).card = 2 := by decide
  have h3 : (fiber (univ : Finset Model.{u}) 3).card = 1 := by decide
  simp only [hfiber, Fin.sum_univ_succ, Fin.sum_univ_zero]
  change min k (fiber univ 0).card + (min k (fiber univ 1).card +
    (min k (fiber univ 2).card + (min k (fiber univ 3).card + 0))) = _
  rw [h0, h1, h2, h3]
  omega

private theorem indep_iff_colorable_one {V : Type*} {G : SimpleGraph V} (S : Finset V) :
    G.IsIndepSet (S : Set V) ↔ (G.induce (S : Set V)).Colorable 1 := by
  rw [colorable_one_iff, eq_bot_iff_forall_not_adj]
  constructor
  · intro h x y hadj
    exact h x.property y.property (G.ne_of_adj hadj) hadj
  · intro h x hx y hy _ hadj
    exact h ⟨x, hx⟩ ⟨y, hy⟩ hadj

private theorem always_two_rejected : ¬ arena.{u}.Law alwaysTwo.{u} := by
  intro h
  have h₁ : ∀ I : Finset (ULift.{u} (Fin 9)),
      Maximal (fun T : Finset (ULift.{u} (Fin 9)) =>
        clusterGraph.IsIndepSet (T : Set (ULift.{u} (Fin 9)))) I → 4 ≤ I.card := by
    intro I hI
    simp only [indep_iff_colorable_one] at hI
    have hcard : I.card = 4 := by simpa using maximal_colorable_card 1 I hI
    exact hcard.ge
  have h₂ : ∀ S : Finset (ULift.{u} (Fin 9)),
      Maximal (fun T : Finset (ULift.{u} (Fin 9)) =>
        (clusterGraph.induce (T : Set (ULift.{u} (Fin 9)))).Colorable 2) S → S.card = 7 := by
    intro S hS
    simpa using maximal_colorable_card 2 S hS
  obtain ⟨v, hv⟩ := h clusterGraph 4 7 (by decide) rfl (by simp) h₁ h₂
  exact (by decide : ¬ (2 : ℕ) ≤ 1) hv

private theorem actual_depends : ObservationalDependence signature.{u} actual.{u} := by
  classical
  let x : ULift.{u} (Fin 9) := ULift.up 0
  let y : ULift.{u} (Fin 9) := ULift.up 8
  refine fun _ => ⟨⟨ULift.{u} (Fin 9), inferInstance, clusterGraph⟩, x, y, ?_⟩
  change clusterGraph.degree x ≠ clusterGraph.degree y
  have hx : 0 < clusterGraph.degree x := (clusterGraph.degree_pos_iff_exists_adj x).mpr
    ⟨ULift.up 1, by
      change group (ULift.up 0 : Model.{u}) = group (ULift.up 1) ∧
        (ULift.up 0 : Model.{u}) ≠ ULift.up 1
      decide⟩
  have hy : clusterGraph.degree y = 0 := by
    apply (clusterGraph.degree_eq_zero y).mpr
    intro v
    rcases v with ⟨v⟩
    change ¬ (group y = group (ULift.up v : Model.{u}) ∧ y ≠ ULift.up v)
    fin_cases v <;> decide
  omega

noncomputable def evidence : Registration arena.{u} (type_of% (@result.{u})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@result.{u}, alwaysTwo, always_two_rejected⟩
  sensitivity := by
    constructor
    · intro role
      exact ⟨alwaysTwo, fun other hne => (hne (Subsingleton.elim other role)).elim,
        rfl, always_two_rejected⟩
    · intro anchor
      exact nomatch anchor
  dependence := actual_depends

open scoped Classical in
noncomputable def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, u + 1, u, 0, 0, 0, 0}
      (@result.{u}) (Realization signature.{u}) Type Unit where
  unitName := `D5.S3.Combinatorics.Graph.Products.BoyerGapThreeDeficitTwo.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Products.BoyerGapThreeDeficitTwo.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p v =>
    letI := p.2.1
    p.2.2.degree v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Products.BoyerGapThreeDeficitTwo
    definition := none
    coordinates := #[0, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "fn", "arg"]
      stateBinder := 10
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Products.BoyerGapThreeDeficitTwo
