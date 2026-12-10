import D5.S3.Combinatorics.Graph.Coloring.BoyerProblemOne
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Combinatorics.Graph.Coloring.BoyerProblemOne

open SimpleGraph LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Graph.Coloring.BoyerProblemOne

universe u

noncomputable section

abbrev triangleTestSignature : Signature where
  Params := Type u
  State V := SimpleGraph V
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ V := SimpleGraph V
  Anchor := Empty
  finiteAnchor := inferInstance

def triangleTestActual : Realization triangleTestSignature.{u} :=
  realize triangleTestSignature (fun _ _ G => Gᶜ) (fun e => nomatch e)

private def triangleTestRejected : Realization triangleTestSignature.{u} :=
  realize triangleTestSignature (fun _ _ _ => ⊤) (fun e => nomatch e)

abbrev triangleTestArena : Arena where
  signature := triangleTestSignature.{u}
  Law R := ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) {k : ℕ},
    2 * k + 2 ≤ Fintype.card V →
    (PaperSequence G k ↔ (R.readout () V G).CliqueFree 3 ∧ HallPartition Gᶜ k)

private theorem triangleTestRejectedLaw : ¬ triangleTestArena.{u}.Law triangleTestRejected := by
  intro h
  let V := ULift.{u} (Fin 3)
  have hn : 2 * 0 + 2 ≤ Fintype.card V := by simp [V]
  have hbot : (⊥ : SimpleGraph V).CliqueFree 3 := by simp
  have hhall : HallPartition (⊥ : SimpleGraph V) 0 := by
    refine ⟨∅, by simp, ?_, ?_⟩
    · intro x _ y _ _ hxy
      exact hxy
    intro Y _ hY
    have hYempty : Y = ∅ := (Set.ncard_eq_zero (s := Y)).mp hY
    subst Y
    exact ⟨⊥, by simp [Subgraph.IsMatching], by simp, by simp⟩
  have hp : PaperSequence (⊤ : SimpleGraph V) 0 := (result ⊤ hn).mpr (by
    rw [compl_top]
    exact ⟨hbot, hhall⟩)
  have htop : (⊤ : SimpleGraph V).CliqueFree 3 := ((h ⊤ hn).mp hp).1
  have hclique : (⊤ : SimpleGraph V).IsNClique 3 Finset.univ := by
    exact ⟨IsClique.top _, by simp [V]⟩
  exact htop _ hclique

private theorem triangleTestDependence :
    ObservationalDependence triangleTestSignature.{u} triangleTestActual := by
  intro i
  let V := ULift.{u} (Fin 2)
  refine ⟨V, ⊥, ⊤, ?_⟩
  intro he
  simp [triangleTestActual, realize] at he

def resultFamily : Registration triangleTestArena.{u} (type_of% @result.{u}) where
  actual := triangleTestActual
  bridge := Iff.rfl
  variation := ⟨@result.{u}, triangleTestRejected, triangleTestRejectedLaw⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨triangleTestRejected, ?_, rfl, triangleTestRejectedLaw⟩
      intro j hj
      exact (hj (Subsingleton.elim j i)).elim
    · intro e
      exact nomatch e
  dependence := triangleTestDependence

def resultRegistration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@result.{u}) (Realization triangleTestSignature.{u}) Unit Unit where
  unitName := `Reg.D5.S3.Combinatorics.Graph.Coloring.BoyerProblemOne.resultUnit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Coloring.BoyerProblemOne.resultFamily
  realizationSource := none
  generated := false
  arena := .source ⟨triangleTestArena.{u}⟩
  objectArena := .source ⟨triangleTestArena.{u}⟩
  catalog := .anonymous
  localNames := false
  realization := .source triangleTestArena.{u} ⟨resultFamily.{u}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize triangleTestSignature.{u} (fun _ _ G => Gᶜ)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Coloring.BoyerProblemOne
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Coloring.BoyerProblemOne
