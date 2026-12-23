import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingGlobalGapMinimum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source readout for the attained gap coefficient compared with its value at unit scale. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingGlobalGapMinimum

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingGlobalGapMinimum
  (gap_strictly_minimized_at_unit_scale)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient (quadraticGapQuotient)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (normalizedCost)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Set

open Filter
open scoped Topology

private abbrev comparisonSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ → ℝ)

private def comparisonActual : Realization comparisonSignature :=
  realize comparisonSignature (fun _ _ => normalizedCost) (fun e => nomatch e)

private def comparisonZero : Realization comparisonSignature :=
  realize comparisonSignature (fun _ _ _ _ => 0) (fun e => nomatch e)


private def comparisonArena : Arena where
  signature := comparisonSignature
  Law R :=
    let profile := R.readout () ()
    ∀ a b : ℝ → ℝ,
      (∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧
        IsMinOn (profile t) (Ioo 0 1) (a t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
        IsMinOn (quadraticGapQuotient (profile t) (a t)) (Ioo 0 1) (b t)) →
      ∀ t ∈ Ioo (0 : ℝ) 1,
        quadraticGapQuotient (profile 1) (a 1) (b 1) <
          quadraticGapQuotient (profile t) (a t) (b t)

private theorem comparisonZero_rejected : ¬ comparisonArena.Law comparisonZero := by
  intro law
  let a (_ : ℝ) : ℝ := 1 / 2
  let b (_ : ℝ) : ℝ := 1 / 4
  have ha : ∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧
      IsMinOn (fun _ : ℝ => (0 : ℝ)) (Ioo 0 1) (a t) := by
    intro t _
    refine ⟨by norm_num [a], ?_⟩
    intro x _
    change (0 : ℝ) ≤ 0
    exact le_rfl
  have hb : ∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a t))
        (Ioo 0 1) (b t) := by
    intro t _
    refine ⟨by norm_num [b], ?_⟩
    intro x _
    change quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a t) (b t) ≤
      quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a t) x
    simp [quadraticGapQuotient]
  have h := law a b ha hb (3/4) (by norm_num)
  change quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a 1) (b 1) <
    quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (a (3/4)) (b (3/4)) at h
  simp [quadraticGapQuotient, a, b] at h


private theorem comparisonDependence : ObservationalDependence comparisonSignature comparisonActual := by
  intro i
  have hi : i = () := Subsingleton.elim _ _
  subst i
  refine ⟨(),0, 1, ?_⟩
  intro he
  have h := congrFun he (3 / 4)
  change normalizedCost 0 (3 / 4) = normalizedCost 1 (3 / 4) at h
  unfold normalizedCost at h
  norm_num [show (1 : ℝ) - 1 * (3 / 4) = (1 / 2)^2 by norm_num] at h

def comparisonFamily : Registration comparisonArena (type_of% @gap_strictly_minimized_at_unit_scale) where
  actual := comparisonActual
  bridge := Iff.rfl
  variation := ⟨gap_strictly_minimized_at_unit_scale, comparisonZero, comparisonZero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity comparisonArena.Law
    comparisonActual comparisonZero comparisonZero_rejected
  dependence := comparisonDependence

set_option linter.style.longLine false in
def comparisonAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@gap_strictly_minimized_at_unit_scale) (Realization comparisonSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingGlobalGapMinimum.gap_strictly_minimized_at_unit_scale.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingGlobalGapMinimum.comparisonFamily
  realizationSource := none
  generated := false
  arena := .source ⟨comparisonArena⟩
  objectArena := .source ⟨comparisonArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source comparisonArena ⟨comparisonFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize comparisonSignature comparisonActual.readout comparisonActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingGlobalGapMinimum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingGlobalGapMinimum
  (sharp_uniform_three_design_quadratic_gap)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling (threeDesignCost)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (samplingCost_normalize)

private def uniformGapArena : Arena where
  signature := comparisonSignature
  Law R :=
    let profile := R.readout () ()
    ∀ (a b : ℝ → ℝ),
      (∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (profile t) (Ioo 0 1) (a t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
        IsMinOn (quadraticGapQuotient (profile t) (a t)) (Ioo 0 1) (b t)) →
      IsGreatest {k : ℝ | ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y : ℝ, 0 < x → x < y → y ≤ 1 →
        threeDesignCost t (a t) 1 + k * (8 - 2 * t) * (x / y - a t) ^ 2 ≤
          y ^ 3 * threeDesignCost t x y}
        (quadraticGapQuotient (profile 1) (a 1) (b 1))

private theorem constant_profile_readout
    {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    (∀ t ∈ Ioc (0 : ℝ) 1, (fun _ : ℝ => a) t ∈ Ioo 0 1 ∧
      IsMinOn (fun _ : ℝ => (0 : ℝ)) (Ioo 0 1) a) ∧
    (∀ t ∈ Ioc (0 : ℝ) 1, (fun _ : ℝ => b) t ∈ Ioo 0 1 ∧
      IsMinOn (quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) a) (Ioo 0 1) b) := by
  constructor
  · intro t _
    refine ⟨ha, ?_⟩
    intro x _
    change (0 : ℝ) ≤ 0
    exact le_rfl
  · intro t _
    refine ⟨hb, ?_⟩
    intro x _
    change quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) a b ≤
      quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) a x
    simp [quadraticGapQuotient]

private theorem uniformGapZero_rejected : ¬ uniformGapArena.Law comparisonZero := by
  intro law
  have ha : (7 / 16 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hb : (1 / 4 : ℝ) ∈ Ioo 0 1 := by norm_num
  have hx : (3 / 4 : ℝ) ∈ Ioo 0 1 := by norm_num
  have ht : (1 : ℝ) ∈ Ioc 0 1 := by norm_num
  have hmin := constant_profile_readout ha hb
  have hgreat := law (fun _ => 7 / 16) (fun _ => 1 / 4) hmin.1 hmin.2
  have hbound := hgreat.1 1 ht (3 / 4) 1 hx.1 hx.2 le_rfl
  change threeDesignCost 1 (7 / 16) 1 +
      quadraticGapQuotient (fun _ : ℝ => (0 : ℝ)) (7 / 16) (1 / 4) *
        (8 - 2 * 1) * ((3 / 4) / 1 - (7 / 16)) ^ 2 ≤
      (1 : ℝ) ^ 3 * threeDesignCost 1 (3 / 4) 1 at hbound
  simp only [quadraticGapQuotient, sub_self, zero_div, one_pow, one_mul] at hbound
  rw [samplingCost_normalize ht ha, samplingCost_normalize ht hx] at hbound
  unfold normalizedCost at hbound
  norm_num [show (1 : ℝ) - 1 * (7 / 16) = (3 / 4) ^ 2 by norm_num,
    show (1 : ℝ) - 1 * (3 / 4) = (1 / 2) ^ 2 by norm_num] at hbound

def uniformGapFamily : Registration uniformGapArena (type_of% @sharp_uniform_three_design_quadratic_gap) where
  actual := comparisonActual
  bridge := Iff.rfl
  variation := ⟨sharp_uniform_three_design_quadratic_gap, comparisonZero, uniformGapZero_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity uniformGapArena.Law
    comparisonActual comparisonZero uniformGapZero_rejected
  dependence := comparisonDependence

set_option linter.style.longLine false in
def uniformGapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_uniform_three_design_quadratic_gap) (Realization comparisonSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingGlobalGapMinimum.sharp_uniform_three_design_quadratic_gap.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingGlobalGapMinimum.uniformGapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨uniformGapArena⟩
  objectArena := .source ⟨uniformGapArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source uniformGapArena ⟨uniformGapFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize comparisonSignature comparisonActual.readout comparisonActual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingGlobalGapMinimum
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingGlobalGapMinimum
