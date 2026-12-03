import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The outer depth criterion reads the scaled inverse norm on the original error box. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter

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

private def arena : Arena where
  signature := signature
  Law R := ∀ {α β γ : ℝ}, 0 ≤ α → 0 < β → 0 ≤ γ →
    let cost := R.readout () ⟨α, β, γ⟩
    let optimal (t : ℝ) (z : ℝ × ℝ) :=
      z ∈ legalRatios ∧ IsMinOn (fun z => cost (t, z)) legalRatios z
    (∀ t ∈ Ioc (0 : ℝ) 1, ∃ z, optimal t z) ∧
    ((∀ t ∈ Ioc (0 : ℝ) 1, ∀ z, optimal t z → z.2 = 1) ↔ α ≤ γ) ∧
    (γ < α → ∀ z, optimal 1 z → z.2 < 1)

private def interiorDesign : ℝ × ℝ := (1/3, 2/3)

private theorem interiorDesign_mem : interiorDesign ∈ legalRatios := by
  norm_num [interiorDesign, legalRatios]

private theorem one_scale : (1 : ℝ) ∈ Ioc 0 1 := by norm_num

private theorem zero_rejected : ¬ arena.Law zeroReadout := by
  intro h
  have hLaw := h (α := 0) (β := 1) (γ := 1) (by norm_num) (by norm_num) (by norm_num)
  have hmin : IsMinOn (fun z => zeroReadout.readout () ⟨0, 1, 1⟩ (1, z))
      legalRatios interiorDesign := by
    intro z hz
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have hz := hLaw.2.1.mpr zero_le_one 1 one_scale interiorDesign ⟨interiorDesign_mem, hmin⟩
  norm_num [interiorDesign] at hz

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  have h := weighted_outer_endpoint_criterion (α := 0) (β := 1) (γ := 1)
    (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨z, hz, hmin⟩ := h.1 1 one_scale
  refine ⟨⟨0, 1, 1⟩, (1, z), (1, interiorDesign), ?_⟩
  intro he
  change weightedCost 0 1 1 1 z.1 z.2 =
    weightedCost 0 1 1 1 interiorDesign.1 interiorDesign.2 at he
  have hbad := h.2.1.mpr zero_le_one 1 one_scale interiorDesign
    ⟨interiorDesign_mem, fun u hu => he.symm.trans_le (hmin hu)⟩
  norm_num [interiorDesign] at hbad

def family : Registration arena (type_of% @weighted_outer_endpoint_criterion) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_outer_endpoint_criterion, zeroReadout, zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroReadout zero_rejected
  dependence := dependence

set_option linter.style.longLine false in
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_outer_endpoint_criterion) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter.weighted_outer_endpoint_criterion.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter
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


private def earlyArena : Arena where
  signature := signature
  Law R := ∀ {α β γ t : ℝ}, 0 ≤ α → 0 < β → 0 ≤ γ → t ∈ Ioc 0 (1/2 : ℝ) →
    let cost := R.readout () ⟨α, β, γ⟩
    (∀ x y : ℝ, 0 < x → x < y → y < 1 → cost (t, (x/y, 1)) < cost (t, (x, y))) ∧
    (∀ z : ℝ × ℝ, z ∈ legalRatios →
      IsMinOn (fun z => cost (t, z)) legalRatios z → z.2 = 1)

private theorem half_scale : (1/2 : ℝ) ∈ Ioc 0 (1/2 : ℝ) := by norm_num

private theorem early_zero_rejected : ¬ earlyArena.Law zeroReadout := by
  intro h
  have hbad : (0 : ℝ) < 0 :=
    (h (α := 1) (β := 1) (γ := 0) (by norm_num) (by norm_num) (by norm_num) half_scale).1
      (1/3) (2/3) (by norm_num) (by norm_num) (by norm_num)
  exact (lt_irrefl 0) hbad

private theorem early_dependence : ObservationalDependence signature actual := by
  intro _
  let x : ℝ := 1/3
  let y : ℝ := 2/3
  let t : ℝ := 1/2
  have h :=
    (weighted_outer_early_scale (α := 1) (β := 1) (γ := 0)
      (by norm_num) (by norm_num) (by norm_num) half_scale).1
      x y (by norm_num [x]) (by norm_num [x, y]) (by norm_num [y])
  refine ⟨⟨1, 1, 0⟩, (t, (x/y, 1)), (t, (x, y)), ?_⟩
  exact h.ne

def earlyFamily : Registration earlyArena (type_of% @weighted_outer_early_scale) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@weighted_outer_early_scale, zeroReadout, early_zero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    earlyArena.Law actual zeroReadout early_zero_rejected
  dependence := early_dependence

set_option linter.style.longLine false in
def earlyAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_outer_early_scale) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter.weighted_outer_early_scale.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter.earlyFamily
  realizationSource := none
  generated := false
  arena := .source ⟨earlyArena⟩
  objectArena := .source ⟨earlyArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source earlyArena ⟨earlyFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedOuter
