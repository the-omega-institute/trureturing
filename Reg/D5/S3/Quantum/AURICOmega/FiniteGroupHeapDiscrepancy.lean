import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.Quantum.AURICOmega.FiniteGroupHeapDiscrepancy
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Group.ULift

/-! The number of failed heap comparisons in the quarter bound. -/

set_option autoImplicit false

namespace Reg.D5.S3.Quantum.AURICOmega.FiniteGroupHeapDiscrepancy

open _root_.D5.S3.Quantum.AURICOmega.FiniteGroupHeapDiscrepancy (heap_discrepancy_quarter)
open _root_.Omega.Algebra.Group.HeapDiscrepancy (nonidentityInvolutionCount heapDiscrepancyCount)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

universe u v

private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)
private abbrev Cyclic := Multiplicative (ZMod 4)

private theorem count_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    nonidentityInvolutionCount G = (Finset.univ.filter (fun x : G => x ≠ 1 ∧ x * x = 1)).card := by
  unfold nonidentityInvolutionCount
  apply congrArg Finset.card
  apply Finset.filter_congr_decidable

private theorem klein_count : nonidentityInvolutionCount Klein = 3 := by
  rw [count_eq]
  decide

private theorem cyclic_count : nonidentityInvolutionCount Cyclic = 1 := by
  rw [count_eq]
  decide

private theorem ulift_count (G : Type*) [Group G] [Fintype G] :
    nonidentityInvolutionCount (ULift.{u} G) = nonidentityInvolutionCount G := by
  classical
  unfold nonidentityInvolutionCount
  apply Finset.card_bij (fun x _ => x.down)
  · intro a ha
    cases a with
    | up a =>
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      exact ⟨fun e => ha.1 (ULift.ext e), congrArg ULift.down ha.2⟩
  · intro a _ b _ h
    exact ULift.ext h
  · intro b hb
    refine ⟨ULift.up b, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact ⟨fun e => hb.1 (congrArg ULift.down e), ULift.ext hb.2⟩

private abbrev parameters :=
  Σ G : Type u, Σ H : Type v, Σ _ : Group G, Σ _ : Group H, Fintype G

private abbrev sig : Signature where
  Params := parameters.{u,v}
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization sig.{u,v} :=
  realize sig (fun _ _ n => 4 * n) (fun e => nomatch e)

private def rejected : Realization sig.{u,v} :=
  realize sig (fun _ _ _ => 0) (fun e => nomatch e)

private def tableEquiv : ULift.{u} Klein ≃ ULift.{v} Cyclic :=
  Fintype.equivOfCardEq (by
    simp only [Fintype.card_ulift, Fintype.card_multiplicative, Fintype.card_prod,
      ZMod.card])

private theorem count_gap :
    nonidentityInvolutionCount (ULift.{v} Cyclic) <
      nonidentityInvolutionCount (ULift.{u} Klein) := by
  rw [ulift_count, ulift_count, klein_count, cyclic_count]
  decide

private theorem readout_varies : ObservationalDependence sig.{u,v} actual := by
  intro _
  let groups : parameters.{u,v} :=
    ⟨ULift.{u} Klein, ULift.{v} Cyclic, inferInstance, inferInstance, inferInstance⟩
  refine ⟨groups, 0, 1, ?_⟩
  change 4 * (0 : ℕ) ≠ 4 * 1
  decide

private abbrev unequalArena : Arena where
  signature := sig.{u,v}
  Law R := ∀ {G : Type u} {H : Type v} [gg : Group G] [gh : Group H] [fg : Fintype G] [Fintype H]
    (p : G ≃ H), nonidentityInvolutionCount G ≠ nonidentityInvolutionCount H →
      Fintype.card G ^ 3 ≤ R.readout () ⟨G, H, gg, gh, fg⟩ (heapDiscrepancyCount p)

private theorem unequalRejected : ¬ unequalArena.{u,v}.Law rejected := by
  intro h
  have hbad := h tableEquiv.{u,v} (ne_of_gt count_gap.{u,v})
  change Fintype.card (ULift.{u} Klein) ^ 3 ≤ 0 at hbad
  exact (not_le_of_gt (pow_pos Fintype.card_pos 3)) hbad

def unequalFamily :
    Registration unequalArena.{u,v} (type_of% @heap_discrepancy_quarter.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@heap_discrepancy_quarter.{u,v}, rejected, unequalRejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, unequalRejected⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := readout_varies

def unequalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@heap_discrepancy_quarter.{u,v}) (Realization sig.{u,v}) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.AURICOmega.FiniteGroupHeapDiscrepancy.unequalUnit
  realizationName := `Reg.D5.S3.Quantum.AURICOmega.FiniteGroupHeapDiscrepancy.unequalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨unequalArena.{u,v}⟩
  objectArena := .source ⟨unequalArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source unequalArena.{u,v} ⟨unequalFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u,v} (fun _ _ n => 4 * n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.AURICOmega.FiniteGroupHeapDiscrepancy
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Quantum.AURICOmega.FiniteGroupHeapDiscrepancy
