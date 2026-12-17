import D5.S3.Combinatorics.Poset.PreorderPolytope.PreorderShelling
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Order.ULift

namespace Reg.D5.S3.Combinatorics.Poset.PreorderPolytope.PreorderShelling

open _root_.PreorderShelling
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

universe u

noncomputable section

private abbrev Parameters :=
  Σ (E : Type u) (f : Fintype E) (p : Preorder E), @Facet _ (@orderComplex E f p)

private abbrev signature : Signature where
  Params := Parameters
  State p := @Vertex p.1 p.2.1 p.2.2.1
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ p := Finset (@Vertex p.1 p.2.1 p.2.2.1)
  Anchor := Empty
  finiteAnchor := inferInstance

private def eraseVertex (p : Parameters) (z : signature.State p) :
    signature.Output () p := by
  classical
  letI : Fintype p.1 := p.2.1
  exact p.2.2.2.val.erase z

private def actual : Realization signature :=
  realize signature (fun _ => eraseVertex) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ p _ => p.2.2.2.val) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := by
    classical
    exact ∀ (E : Type u) [f : Fintype E] [p : Preorder E],
      Finite (Facet (orderComplex (E := E))) ∧
      Nonempty (Facet (orderComplex (E := E))) ∧
      (∀ F : Facet (orderComplex (E := E)), F.val.card = Fintype.card E + 1) ∧
      ∃ earlier : Facet (orderComplex (E := E)) → Facet (orderComplex (E := E)) → Prop,
        IsStrictTotalOrder (Facet (orderComplex (E := E))) earlier ∧
        ∀ ⦃F G : Facet (orderComplex (E := E))⦄, earlier F G →
          ∃ H : Facet (orderComplex (E := E)), earlier H G ∧
            ∃ z ∈ G.val, z ∉ F.val ∧ H.val ∩ G.val = R.readout () ⟨E, f, p, G⟩ z

private theorem pair_feasible {E : Type u} [DecidableEq E] [Fintype E] [Preorder E] {x y : E}
    (h : x ≠ y) :
    MatrixEhrhartZeta.Point 1 (content [x, y]) := by
  classical
  intro I _
  calc
    ∑ e ∈ I, content [x, y] e ≤ ∑ _e ∈ I, 1 := by
      apply Finset.sum_le_sum
      intro e _
      by_cases hx : e = x
      · subst e
        simp [content, h]
      by_cases hy : e = y
      · subst e
        simp [content, h, Ne.symm h]
      · simp [content, Ne.symm hx, Ne.symm hy]
    _ = 1 * I.card := by simp

private theorem two_facets :
    ∃ F G : Facet (orderComplex (E := ULift.{u} (Fin 2))), F ≠ G := by
  classical
  let x : ULift.{u} (Fin 2) := ⟨0⟩
  let y : ULift.{u} (Fin 2) := ⟨1⟩
  have hxy : x ≠ y := by
    intro h
    have h' := congrArg ULift.down h
    change (0 : Fin 2) = 1 at h'
    omega
  let w : Word (ULift.{u} (Fin 2)) := ⟨[x, y], by simp, pair_feasible hxy⟩
  let v : Word (ULift.{u} (Fin 2)) := ⟨[y, x], by simp, pair_feasible hxy.symm⟩
  refine ⟨wordFacetEquiv w, wordFacetEquiv v, ?_⟩
  intro he
  have h := congrArg Subtype.val (wordFacetEquiv.injective he)
  exact hxy (List.cons.inj h).1

private theorem rejected_law : ¬ arena.{u}.Law rejected := by
  classical
  intro h
  obtain ⟨_, _, hcard, earlier, horder, hridge⟩ := h (ULift.{u} (Fin 2))
  let := horder
  obtain ⟨F, G, hne⟩ := two_facets
  have impossible (A B : Facet (orderComplex (E := ULift.{u} (Fin 2))))
      (hab : earlier A B) : False := by
    obtain ⟨H, hHB, z, _, _, heq⟩ := hridge hab
    change H.val ∩ B.val = B.val at heq
    have hsub : B.val ⊆ H.val := by
      intro a ha
      rw [← heq] at ha
      exact (Finset.mem_inter.mp ha).1
    have hval := Finset.eq_of_subset_of_card_le hsub (by rw [hcard H, hcard B])
    have hBH : B = H := Subtype.ext hval
    exact (irrefl_of earlier B) (hBH.symm ▸ hHB)
  rcases trichotomous_of earlier F G with hFG | he | hGF
  · exact impossible F G hFG
  · exact hne he
  · exact impossible G F hGF

private theorem dependence : ObservationalDependence signature.{u} actual := by
  classical
  intro i
  cases i
  obtain ⟨G, _, _⟩ := two_facets
  have hcard := (result (ULift.{u} (Fin 2))).2.2.1 G
  have hlarge : 1 < G.val.card := by simpa using hcard ▸ (by decide : 1 < 2 + 1)
  obtain ⟨v, hv, w, _, hne⟩ := Finset.one_lt_card.mp hlarge
  refine ⟨⟨ULift.{u} (Fin 2), inferInstance, inferInstance, G⟩, v, w, ?_⟩
  intro he
  simp only [actual, realize, eraseVertex] at he
  have hm := congrArg (fun s => v ∈ s) he
  simp [Finset.mem_erase, hne, hv] at hm

def sourceRegistration : Registration arena.{u} claim.{u} where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨result, rejected, rejected_law⟩
  sensitivity := by
    refine ⟨?_, fun e => nomatch e⟩
    intro i
    refine ⟨rejected, ?_, rfl, rejected_law⟩
    intro j h
    exact (h (Subsingleton.elim j i)).elim
  dependence := dependence

/-- Observe the ridge erasure at a vertex of the later facet. -/
def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@_root_.PreorderShelling.result.{u}) (Realization signature.{u}) Unit Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Poset.PreorderPolytope.PreorderShelling.unit
  realizationName :=
    `Reg.D5.S3.Combinatorics.Poset.PreorderPolytope.PreorderShelling.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ => eraseVertex) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Poset.PreorderPolytope.PreorderShelling
    definition := some {
      owner := `D5.S3.Combinatorics.Poset.PreorderPolytope.PreorderShelling
      name := `PreorderShelling.claim
      path := #[] }
    coordinates := #[0, 5]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "arg", "body", "arg",
        "body", "body", "body", "arg", "body", "arg", "arg", "body", "arg", "arg", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[] }

end

end Reg.D5.S3.Combinatorics.Poset.PreorderPolytope.PreorderShelling
