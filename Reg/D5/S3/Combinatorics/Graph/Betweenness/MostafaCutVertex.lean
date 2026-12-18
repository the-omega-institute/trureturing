import D5.S3.Combinatorics.Graph.Betweenness.MostafaCutVertex
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import Mathlib.Combinatorics.SimpleGraph.Star

/-! The Kendall reversal threshold in the maximum-degree deletion theorem. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Betweenness.MostafaCutVertex

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit SimpleGraph MostafaPerfectReversal MostafaSpearmanGraph

noncomputable section

universe u

private abbrev Params :=
  Σ V : Type u, Σ _ : Fintype V, Σ _ : LinearOrder V,
    Σ G : SimpleGraph V, DecidableRel G.Adj

private abbrev tauSignature : Signature where
  Params := Params.{u}
  State _ := ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization tauSignature.{u} :=
  realize tauSignature (fun _ _ x => @decide (x = -1) (Classical.propDecidable _))
    (fun e => nomatch e)

private def acceptAll : Realization tauSignature.{u} :=
  realize tauSignature (fun _ _ _ => true) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := tauSignature.{u}
  Law R := ∀ {V : Type u} [f : Fintype V] [l : LinearOrder V] (G : SimpleGraph V)
    [a : DecidableRel G.Adj], G.Connected →
    0 < tauDenominator (fun x => G.degree x) (betweenness G) →
    R.readout () ⟨V, f, l, G, a⟩ (tauB (fun x => G.degree x) (betweenness G)) = true →
    ∀ (v : V), G.degree v = G.maxDegree → (G.induce ({v}ᶜ : Set V)).Preconnected

private theorem bridge :
    (type_of% @preconnected_induce_compl_of_degree_eq_maxDegree_of_tauB_eq_neg_one.{u}) ↔
    arena.{u}.Law actual.{u} := by
  constructor
  · intro h V f l G a hc hp hb v hv
    exact h G hc hp (@of_decide_eq_true _ (Classical.propDecidable _) hb) v hv
  · intro h V f l G a hc hp he v hv
    exact h G hc hp (@decide_eq_true _ (Classical.propDecidable _) he) v hv

private theorem threeVertexStar :
    let V := ULift.{u} (Fin 3)
    let c : V := ⟨0⟩
    let G := starGraph c
    G.Connected ∧ 0 < tauDenominator (fun x => G.degree x) (betweenness G) ∧
    G.degree c = G.maxDegree ∧ ¬ (G.induce ({c}ᶜ : Set V)).Preconnected := by
  let V := ULift.{u} (Fin 3)
  let c : V := ⟨0⟩
  let l : V := ⟨1⟩
  let r : V := ⟨2⟩
  let G := starGraph c
  have hc : G.degree c = 2 := by
    change (starGraph c).degree c = 2
    rw [degree_starGraph_center]
    simp [V]
  have hlc : l ≠ c := by decide
  have hrc : r ≠ c := by decide
  have hl : G.degree l = 1 := degree_starGraph_of_ne_center hlc
  have hcard : 3 ≤ Fintype.card V := by simp [V]
  have hlzero := (tree_zero_iff_leaf G (isTree_starGraph c) hcard l).mpr hl
  have hcnonzero : betweenness G c ≠ 0 := by
    intro hz
    have hone := (tree_zero_iff_leaf G (isTree_starGraph c) hcard c).mp hz
    omega
  have hcpos : 0 < betweenness G c := by
    apply lt_of_le_of_ne _ hcnonzero.symm
    rw [betweenness_eq_ordered]
    exact MostafaGeometry.betweenness_nonneg c
  have hconcordant : 0 < concordant (fun x => G.degree x) (betweenness G) := by
    apply Finset.card_pos.mpr
    refine ⟨(c, l), Finset.mem_filter.mpr ⟨?_, ?_⟩⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by decide⟩
    · simp [comparison, hc, hl, hlzero, hcpos]
  have hpos : 0 < tauDenominator (fun x => G.degree x) (betweenness G) := by
    unfold tauDenominator
    have hcast : (0 : ℝ) < concordant (fun x => G.degree x) (betweenness G) := by
      exact_mod_cast hconcordant
    apply Real.sqrt_pos.2
    positivity
  have hmax : G.degree c = G.maxDegree := by
    apply le_antisymm (G.degree_le_maxDegree c)
    apply G.maxDegree_le_of_forall_degree_le
    intro x
    by_cases hx : x = c
    · rw [hx]
    · rw [hc, degree_starGraph_of_ne_center hx]
      decide
  let l' : ({c}ᶜ : Set V) := ⟨l, hlc⟩
  let r' : ({c}ᶜ : Set V) := ⟨r, hrc⟩
  have hbot : G.induce ({c}ᶜ : Set V) = ⊥ := by
    ext a b
    have ha : a.val ≠ c := a.property
    have hb : b.val ≠ c := b.property
    simp [G, ha, hb]
  refine ⟨connected_starGraph c, hpos, hmax, ?_⟩
  rw [hbot]
  intro h
  have heq := (reachable_bot (u := l') (v := r')).mp (h l' r')
  exact (show l ≠ r by decide) (congrArg Subtype.val heq)

private theorem replacementFails : ¬ arena.{u}.Law acceptAll.{u} := by
  intro h
  let c : ULift.{u} (Fin 3) := ⟨0⟩
  obtain ⟨hc, hp, hm, hdel⟩ := threeVertexStar.{u}
  exact hdel (h (starGraph c) hc hp rfl c hm)

private theorem sensitivity : Sensitivity arena.{u} actual.{u} := by
  constructor
  · intro i
    refine ⟨acceptAll, ?_, ?_, replacementFails⟩
    · intro j h
      exact (h (Subsingleton.elim _ _)).elim
    · funext e
      exact nomatch e
  · intro e
    exact nomatch e

private theorem dependence : ObservationalDependence tauSignature.{u} actual.{u} := by
  intro i
  let c : ULift.{u} (Fin 3) := ⟨0⟩
  refine ⟨⟨ULift.{u} (Fin 3), inferInstance, inferInstance, starGraph c, inferInstance⟩,
    -1, 0, ?_⟩
  intro h
  change @decide ((-1 : ℝ) = -1) (Classical.propDecidable _) =
    @decide ((0 : ℝ) = -1) (Classical.propDecidable _) at h
  have htrue := @decide_eq_true ((-1 : ℝ) = -1) (Classical.propDecidable _) rfl
  have hzero := @of_decide_eq_true ((0 : ℝ) = -1) (Classical.propDecidable _) (h.symm.trans htrue)
  norm_num at hzero

def family : Registration arena.{u}
    (type_of% @preconnected_induce_compl_of_degree_eq_maxDegree_of_tauB_eq_neg_one.{u}) where
  actual := actual
  bridge := bridge
  variation :=
    ⟨bridge.mp (@preconnected_induce_compl_of_degree_eq_maxDegree_of_tauB_eq_neg_one.{u}),
      acceptAll, replacementFails⟩
  sensitivity := sensitivity
  dependence := dependence


def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@preconnected_induce_compl_of_degree_eq_maxDegree_of_tauB_eq_neg_one.{u})
    (Realization tauSignature.{u}) Unit Unit where
  unitName := .str
    ``preconnected_induce_compl_of_degree_eq_maxDegree_of_tauB_eq_neg_one "__information_unit"
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u}⟩
  objectArena := .source ⟨arena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena.{u} ⟨family.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize tauSignature.{u}
    (fun _ _ x => @decide (x = -1) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Betweenness.MostafaCutVertex
    definition := none
    coordinates := #[0, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "domain"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true
    }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

#print axioms family
#print axioms audit

end

end Reg.D5.S3.Combinatorics.Graph.Betweenness.MostafaCutVertex
