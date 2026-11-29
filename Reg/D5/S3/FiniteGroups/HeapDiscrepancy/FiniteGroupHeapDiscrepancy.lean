import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily
import D5.S3.FiniteGroups.HeapDiscrepancy.FiniteGroupHeapDiscrepancy
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.TypeTags.Finite
import Mathlib.Algebra.Group.ULift

/-! Source-bound observations of the failed heap comparisons in both bounds. -/

set_option autoImplicit false

namespace Reg.D5.S3.FiniteGroups.HeapDiscrepancy.FiniteGroupHeapDiscrepancy

open _root_.D5.S3.FiniteGroups.HeapDiscrepancy.FiniteGroupHeapDiscrepancy
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

noncomputable section

universe u v

private abbrev Klein := Multiplicative (ZMod 2 × ZMod 2)
private abbrev Cyclic := Multiplicative (ZMod 4)

private theorem count_eq {G : Type*} [Group G] [Fintype G] [DecidableEq G] :
    nonidentityInvolutionCount G =
      (Finset.univ.filter (fun x : G => x ≠ 1 ∧ x * x = 1)).card := by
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

set_option linter.checkUnivs false in
private abbrev parameters :=
  Σ G : Type u, Σ H : Type v, Σ _ : Group G, Σ _ : Group H, Fintype G

set_option linter.checkUnivs false in
private abbrev sig : Signature where
  Params := parameters.{u,v}
  State _ := ℕ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℕ
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual (coefficient : ℕ) : Realization sig.{u,v} :=
  realize sig (fun _ _ n => coefficient * n) (fun e => nomatch e)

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

private theorem readout_varies (coefficient : ℕ) (h : 0 < coefficient) :
    ObservationalDependence sig.{u,v} (actual coefficient) := by
  intro _
  let groups : parameters.{u,v} :=
    ⟨ULift.{u} Klein, ULift.{v} Cyclic, inferInstance, inferInstance, inferInstance⟩
  refine ⟨groups, 0, 1, ?_⟩
  change coefficient * 0 ≠ coefficient * 1
  simpa only [mul_zero, mul_one] using Nat.ne_of_lt h

set_option linter.checkUnivs false in
private abbrev unequalArena : Arena where
  signature := sig.{u,v}
  Law R := ∀ {G : Type u} {H : Type v} [gg : Group G] [gh : Group H] [fg : Fintype G]
    (p : G ≃ H), nonidentityInvolutionCount G ≠ @nonidentityInvolutionCount H _ (Fintype.ofEquiv G p) →
      Fintype.card G ^ 3 ≤ R.readout () ⟨G, H, gg, gh, fg⟩ (heapDiscrepancyCount p)

private theorem unequalRejected : ¬ unequalArena.{u,v}.Law rejected := by
  intro h
  have hc : @nonidentityInvolutionCount (ULift.{v} Cyclic) _ (Fintype.ofEquiv _ tableEquiv.{u,v}) = nonidentityInvolutionCount (ULift.{v} Cyclic) :=
    congrArg (fun f => @nonidentityInvolutionCount (ULift.{v} Cyclic) _ f) (Subsingleton.elim _ _)
  have hbad := h tableEquiv.{u,v} (by rw [hc]; exact ne_of_gt count_gap.{u,v})
  change Fintype.card (ULift.{u} Klein) ^ 3 ≤ 0 at hbad
  exact (not_le_of_gt (pow_pos Fintype.card_pos 3)) hbad

def unequalFamily :
    Registration unequalArena.{u,v} (type_of% @heap_discrepancy_quarter.{u,v}) where
  actual := actual 4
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
  dependence := readout_varies 4 (by decide)

def unequalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@heap_discrepancy_quarter.{u,v}) (Realization sig.{u,v}) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.FiniteGroupHeapDiscrepancy.unequalUnit
  realizationName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.FiniteGroupHeapDiscrepancy.unequalFamily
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
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.FiniteGroupHeapDiscrepancy
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

set_option linter.checkUnivs false in
private abbrev gapArena : Arena where
  signature := sig.{u,v}
  Law R := ∀ {G : Type u} {H : Type v} [gg : Group G] [gh : Group H] [fg : Fintype G]
    (p : G ≃ H), Nat.dist (nonidentityInvolutionCount G) (@nonidentityInvolutionCount H _ (Fintype.ofEquiv G p)) *
      Fintype.card G ^ 2 ≤ R.readout () ⟨G, H, gg, gh, fg⟩ (heapDiscrepancyCount p)

private theorem gapRejected : ¬ gapArena.{u,v}.Law rejected := by
  intro h
  have hbad := h tableEquiv.{u,v}
  have hc : @nonidentityInvolutionCount (ULift.{v} Cyclic) _ (Fintype.ofEquiv _ tableEquiv.{u,v}) = nonidentityInvolutionCount (ULift.{v} Cyclic) :=
    congrArg (fun f => @nonidentityInvolutionCount (ULift.{v} Cyclic) _ f) (Subsingleton.elim _ _)
  rw [hc] at hbad
  change Nat.dist (nonidentityInvolutionCount (ULift.{u} Klein))
    (nonidentityInvolutionCount (ULift.{v} Cyclic)) *
      Fintype.card (ULift.{u} Klein) ^ 2 ≤ 0 at hbad
  rw [ulift_count, ulift_count, klein_count, cyclic_count] at hbad
  exact (not_le_of_gt (Nat.mul_pos (by decide) (pow_pos Fintype.card_pos 2))) hbad

def gapFamily :
    Registration gapArena.{u,v} (type_of% @heap_discrepancy_involution_gap.{u,v}) where
  actual := actual 2
  bridge := Iff.rfl
  variation := ⟨@heap_discrepancy_involution_gap.{u,v}, rejected, gapRejected⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨rejected, ?_, rfl, gapRejected⟩
      intro j hj
      exact (hj (Subsingleton.elim _ _)).elim
    · intro e
      exact nomatch e
  dependence := readout_varies 2 (by decide)

def gapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@heap_discrepancy_involution_gap.{u,v}) (Realization sig.{u,v}) Unit Unit where
  unitName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.FiniteGroupHeapDiscrepancy.gapUnit
  realizationName := `Reg.D5.S3.FiniteGroups.HeapDiscrepancy.FiniteGroupHeapDiscrepancy.gapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨gapArena.{u,v}⟩
  objectArena := .source ⟨gapArena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source gapArena.{u,v} ⟨gapFamily.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig.{u,v} (fun _ _ n => 2 * n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.FiniteGroups.HeapDiscrepancy.FiniteGroupHeapDiscrepancy
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.FiniteGroups.HeapDiscrepancy.FiniteGroupHeapDiscrepancy
