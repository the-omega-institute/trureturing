import D5.S3.Combinatorics.Graph.Chromatic.EaglesStar
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

/-! The nonnegative branch of the common-sign law as an observation of the
coefficient indexed by a partition. The opposite branch retains its actual coefficients. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Chromatic.EaglesStar

open _root_.D5.S3.Combinatorics.Graph.Chromatic.EaglesStar
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

abbrev signature : Signature where
  Params := Σ V : Type, Σ _ : Fintype V, Σ _ : SimpleGraph V, ℕ
  State s := (@Fintype.card s.1 s.2.1).Partition
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℚ
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ s p => @omegaCoeff s.1 s.2.1 s.2.2.1 s.2.2.2 p)
    (fun e => nomatch e)

def negative : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (l : ℕ), 1 ≤ l →
    (∀ p, 0 ≤ R.readout () ⟨V, inferInstance, G, l⟩ p) ∨
      (∀ p, omegaCoeff G l p ≤ 0)

private theorem edgeless_coeff (p : (Fintype.card (Fin 2)).Partition) :
    omegaCoeff (⊥ : SimpleGraph (Fin 2)) 1 p =
      if p = onesPartition (Fintype.card (Fin 2)) then 2 else 0 := by
  classical
  unfold omegaCoeff
  rw [starPowerCoeff_bot_wide _ (by decide : Fintype.card (Fin 2) ≤ 1 + 1)]
  split_ifs with hp
  · subst p
    have hlen : Fintype.card (Fin 2) - (onesPartition (Fintype.card (Fin 2))).parts.card = 0 := by
      decide
    rw [hlen]
    norm_num
  · simp [hp]

private theorem negative_fails : ¬ arena.Law negative := by
  classical
  intro h
  let p := onesPartition (Fintype.card (Fin 2))
  rcases h (Fin 2) ⊥ 1 (by decide) with hp | hp
  · have hbad : (0 : ℚ) ≤ -1 := hp p
    norm_num at hbad
  · have hp' := hp p
    rw [edgeless_coeff, ite_eq_left rfl] at hp'
    norm_num at hp'

private theorem actual_depends : ObservationalDependence signature actual := by
  classical
  let p := onesPartition (Fintype.card (Fin 2))
  let q : (Fintype.card (Fin 2)).Partition :=
    ⟨{2}, by intro i hi; obtain rfl := Multiset.mem_singleton.mp hi; decide, by decide⟩
  have hqp : q ≠ p := by
    intro h
    have hc := congrArg (fun x : (Fintype.card (Fin 2)).Partition => x.parts.card) h
    change 1 = 2 at hc
    omega
  intro role
  cases role
  refine ⟨⟨Fin 2, inferInstance, ⊥, 1⟩, p, q, ?_⟩
  change omegaCoeff (⊥ : SimpleGraph (Fin 2)) 1 p ≠
    omegaCoeff (⊥ : SimpleGraph (Fin 2)) 1 q
  rw [edgeless_coeff, edgeless_coeff, ite_eq_left rfl, ite_eq_right hqp]
  norm_num

def source : Registration arena Conjecture79 where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨eagles_conjecture79, negative, negative_fails⟩
  sensitivity := by
    constructor
    · intro role
      refine ⟨negative, ?_, rfl, negative_fails⟩
      intro other h
      cases other
      cases role
      exact (h rfl).elim
    · intro anchor
      exact nomatch anchor
  dependence := actual_depends

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      eagles_conjecture79 (Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.Graph.Chromatic.EaglesStar.eagles_conjecture79.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Chromatic.EaglesStar.source
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨source⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize signature (fun _ s p => @omegaCoeff s.1 s.2.1 s.2.2.1 s.2.2.2 p)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Chromatic.EaglesStar
    definition := some {
      owner := `D5.S3.Combinatorics.Graph.Chromatic.EaglesStar
      name := `D5.S3.Combinatorics.Graph.Chromatic.EaglesStar.Conjecture79
      path := #[] }
    coordinates := #[0, 2, 3]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Combinatorics.Graph.Chromatic.EaglesStar
