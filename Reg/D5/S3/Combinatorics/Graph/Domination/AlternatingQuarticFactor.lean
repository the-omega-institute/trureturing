import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Domination.AlternatingQuarticFactor
import Reg.Support.DependentFamily

/-! # The domination-polynomial readout of a finite graph -/

namespace Reg.D5.S3.Combinatorics.Graph.Domination.AlternatingQuarticFactor

open _root_.D5.S3.Combinatorics.Graph.Domination.AlternatingQuarticFactor
open _root_.D5.S3.Combinatorics.Graph.Domination.LeafSupportJoin (domPoly)
open _root_.D5.S3.Combinatorics.Graph.DominatingSetAverage (domSets mem_domSets univ_dominating)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Finset Polynomial

noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

private abbrev signature : Signature where
  Params := Unit
  State _ := SimpleGraph (Fin 8)
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℤ[X]
  Anchor := Empty
  finiteAnchor := inferInstance

private def arena : Arena where
  signature := signature
  Law R :=
    ∃ (G : SimpleGraph (Fin 8)) (p : ℚ[X]),
      G.Connected ∧ p.Monic ∧ p.natDegree = 4 ∧ Irreducible p ∧
        p ∣ (R.readout () () G).map (algebraMap ℤ ℚ) ∧
        letI : Fact ((p.map (algebraMap ℚ p.SplittingField)).Splits) :=
          ⟨SplittingField.splits p⟩
        letI : DecidableEq (p.rootSet p.SplittingField) := Classical.decEq _
        Function.Injective (Gal.galActionHom p p.SplittingField) ∧
          (Gal.galActionHom p p.SplittingField).range =
            alternatingGroup (p.rootSet p.SplittingField)

private def intervention : Realization signature :=
  realize signature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem intervention_rejected : ¬ arena.Law intervention := by
  rintro ⟨G, p, _, _, hdegree, _, hdvd, _, _⟩
  have hone : p ∣ (1 : ℚ[X]) := by simpa [intervention, realize] using hdvd
  have hle := Polynomial.natDegree_le_of_dvd hone one_ne_zero
  simp [hdegree] at hle

private theorem domPoly_eval_one (G : SimpleGraph (Fin 8)) :
    (domPoly G).eval 1 = (domSets G).card := by
  simp [domPoly, Polynomial.eval_finsetSum]

private theorem different_domPoly :
    domPoly (⊤ : SimpleGraph (Fin 8)) ≠ domPoly (⊥ : SimpleGraph (Fin 8)) := by
  classical
  have hbot : domSets (⊥ : SimpleGraph (Fin 8)) = {univ} := by
    ext s
    simp [mem_domSets, SimpleGraph.IsDominating, Finset.eq_univ_iff_forall]
  have htop : ({univ, ({0} : Finset (Fin 8))} : Finset (Finset (Fin 8))) ⊆ domSets ⊤ := by
    intro s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact mem_domSets.mpr (univ_dominating _)
    rw [Finset.mem_singleton] at hs
    subst s
    apply mem_domSets.mpr
    intro v
    by_cases hv : v = 0
    · left
      simp [hv]
    · right
      exact ⟨0, by simp, (SimpleGraph.top_adj _ _).mpr hv⟩
  have hne : (univ : Finset (Fin 8)) ≠ {0} := by decide
  have htop_card : 2 ≤ (domSets (⊤ : SimpleGraph (Fin 8))).card := by
    simpa [hne] using Finset.card_le_card htop
  intro heq
  have heval := congrArg (fun p : ℤ[X] => p.eval 1) heq
  rw [domPoly_eval_one, domPoly_eval_one, hbot, Finset.card_singleton] at heval
  exact (by omega : False)

private def familyRegistration : Registration arena
    (type_of% exists_connected_domination_quartic_alternating) where
  actual := realize signature (fun _ _ G => domPoly G) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨exists_connected_domination_quartic_alternating, intervention,
    intervention_rejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨intervention, ?_, rfl, intervention_rejected⟩
      intro j h
      change Unit at i j
      exact (h (Subsingleton.elim j i)).elim
    · intro i
      exact nomatch i
  dependence := by
    intro i
    exact ⟨(), (⊤ : SimpleGraph (Fin 8)), (⊥ : SimpleGraph (Fin 8)), different_domPoly⟩

def registration_1 : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    (@exists_connected_domination_quartic_alternating)
    (type_of% (realize signature (fun _ _ G => domPoly G) (fun e => nomatch e)))
    (SimpleGraph (Fin 8)) Unit := {
  unitName := `Reg.D5.S3.Combinatorics.Graph.Domination.AlternatingQuarticFactor.exists_connected_domination_quartic_alternating.__information_unit
  realizationName := ``familyRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := true
  realization := .source arena ⟨familyRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ G => domPoly G) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Domination.AlternatingQuarticFactor
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "arg", "arg", "arg", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `autoImplicit, value := .bool false },
    { name := `relaxedAutoImplicit, value := .bool false }] }

end
end Reg.D5.S3.Combinatorics.Graph.Domination.AlternatingQuarticFactor
