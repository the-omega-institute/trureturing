import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The outer depth transition reads the scaled inverse norm on the original error box. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (legalRatios)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℝ, Σ _ : ℝ, ℝ)
    (fun _ => ℝ × (ℝ × ℝ)) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ w p => weightedCost w.1 w.2.1 w.2.2 p.1 p.2.1 p.2.2)
    (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def interiorDesign : ℝ × ℝ := (1 / 3, 2 / 3)

private theorem interiorDesign_mem : interiorDesign ∈ legalRatios := by
  norm_num [interiorDesign, legalRatios]

private theorem one_scale : (1 : ℝ) ∈ Ioc 0 1 := by norm_num

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  have hscale : (1 / 2 : ℝ) ∈ Ioc 0 (1 / 2 : ℝ) := by norm_num
  have h := (weighted_outer_early_scale (α := 1) (β := 1) (γ := 0)
    (by norm_num) (by norm_num) (by norm_num) hscale).1
    (1 / 3) (2 / 3) (by norm_num) (by norm_num) (by norm_num)
  exact ⟨⟨1, 1, 0⟩, (1 / 2, ((1 / 3) / (2 / 3), 1)), (1 / 2, interiorDesign), h.ne⟩

private def transitionArena : Arena where
  signature := signature
  Law R := ∀ {α β γ : ℝ}, 0 ≤ α → 0 < β → 0 ≤ γ →
    let cost := R.readout () ⟨α, β, γ⟩
    let optimal (t : ℝ) (z : ℝ × ℝ) := z ∈ legalRatios ∧
      IsMinOn (fun p => cost (t, p)) legalRatios z
    ∃ z₁, optimal 1 z₁ ∧ (∀ t ∈ Ioc (0 : ℝ) 1, ∃! z, optimal t z) ∧
      ∀ t ∈ Ioc (0 : ℝ) 1, ∀ z, optimal t z → t * z.2 = min t z₁.2

private theorem transition_zero_rejected : ¬ transitionArena.Law zeroReadout := by
  intro h
  have horiginal := h (α := 0) (β := 1) (γ := 1) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨_, _, huniq, _⟩ := horiginal
  obtain ⟨z, _, hz⟩ := huniq 1 one_scale
  have hfirst := hz interiorDesign ⟨interiorDesign_mem, fun _ _ => by
    change (0 : ℝ) ≤ 0
    exact le_rfl⟩
  have hsecond := hz ((1 / 3 : ℝ), 1) ⟨by norm_num [legalRatios], fun _ _ => by
    change (0 : ℝ) ≤ 0
    exact le_rfl⟩
  have hbad := congrArg Prod.snd (hfirst.trans hsecond.symm)
  norm_num [interiorDesign] at hbad

def transitionFamily : Registration transitionArena (type_of% @weighted_outer_unique_transition) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_outer_unique_transition, zeroReadout, transition_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    transitionArena.Law actual zeroReadout transition_zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def transitionAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_outer_unique_transition) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition.weighted_outer_unique_transition.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition.transitionFamily
  realizationSource := none
  generated := false
  arena := .source ⟨transitionArena⟩
  objectArena := .source ⟨transitionArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source transitionArena ⟨transitionFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev triangleSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ)
    (fun _ => Set (ℝ × ℝ))

private def triangleActual : Realization triangleSignature :=
  realize triangleSignature (fun _ _ cap => depthTriangle cap) (fun e => nomatch e)

private def triangleRejected : Realization triangleSignature :=
  realize triangleSignature (fun _ _ _ => ({(0, 0), (2, 0)} : Set (ℝ × ℝ))) (fun e => nomatch e)

private def triangleArena : Arena where
  signature := triangleSignature
  Law obs := ∀ cap : ℝ, Convex ℝ (obs.readout () () cap)

private theorem triangle_rejected_fails : ¬ triangleArena.Law triangleRejected := by
  intro h
  have hc : Convex ℝ ({(0, 0), (2, 0)} : Set (ℝ × ℝ)) := h 1
  have hx : ((0, 0) : ℝ × ℝ) ∈ ({(0, 0), (2, 0)} : Set (ℝ × ℝ)) := by simp
  have hy : ((2, 0) : ℝ × ℝ) ∈ ({(0, 0), (2, 0)} : Set (ℝ × ℝ)) := by simp
  have hMid := hc hx hy
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) + 1 / 2 = 1)
  norm_num [Prod.smul_mk, smul_eq_mul] at hMid

private theorem triangle_dependence : ObservationalDependence triangleSignature triangleActual := by
  intro role
  cases role
  refine ⟨(), 0, 1, ?_⟩
  change depthTriangle 0 ≠ depthTriangle 1
  intro h
  have hmem : ((1 / 2, 1) : ℝ × ℝ) ∈ depthTriangle 1 := by norm_num [depthTriangle]
  rw [← h] at hmem
  norm_num [depthTriangle] at hmem

def triangleFamily : Registration triangleArena (type_of% @depthTriangle_convex) where
  actual := triangleActual
  bridge := Iff.rfl
  variation := ⟨depthTriangle_convex, triangleRejected, triangle_rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity triangleArena.Law triangleActual
    triangleRejected triangle_rejected_fails
  dependence := triangle_dependence

set_option linter.style.longLine false in
def triangleAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@depthTriangle_convex) (Realization triangleSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition.depthTriangle_convex.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition.triangleFamily
  realizationSource := none
  generated := false
  arena := .source ⟨triangleArena⟩
  objectArena := .source ⟨triangleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source triangleArena ⟨triangleFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize triangleSignature triangleActual.readout triangleActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
