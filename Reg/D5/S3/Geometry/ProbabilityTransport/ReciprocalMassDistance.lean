import D5.S3.Geometry.ProbabilityTransport.ReciprocalMassDistance
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The reciprocal distance formula depends on the original density. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.ReciprocalMassDistance

namespace Distance

open _root_.CostTransport.ReciprocalMassDistance
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set Filter
open scoped ENNReal

noncomputable section

private abbrev BudgetSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ → ℝ) (fun _ => ℝ → ℝ)

private def actual : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ budget => budget) (fun a => nomatch a)

private def rejected : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := BudgetSignature
  Law O := ∀ (Q : Measure ℝ) [IsFiniteMeasure Q] [NeZero Q]
      (e : ℝ → ℝ) (_he : Integrable e Q)
      {c : ℝ} (_hc : 0 < c) (_hQ : ∀ᵐ w ∂Q, c ≤ w),
      sInf (massZeroCosts Q e) =
        |∫ w, O.readout () () e w ∂Q| / (essSup (fun w => ENNReal.ofReal w) Q).toReal

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let Q : Measure ℝ := Measure.dirac 2
  have hQ : ∀ᵐ w ∂Q, (1 : ℝ) ≤ w := by norm_num [Q, ae_dirac_eq]
  have h := law Q (1 : ℝ → ℝ) (integrable_const 1) zero_lt_one hQ
  have hActual := distance_eq_div_essential_endpoint Q (1 : ℝ → ℝ) (integrable_const 1)
    zero_lt_one hQ
  have hReadout : rejected.readout () () (1 : ℝ → ℝ) = 0 := rfl
  rw [hReadout, hActual] at h
  norm_num [Q, integral_dirac] at h

def family : Registration arena (type_of% @distance_eq_div_essential_endpoint) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@distance_eq_div_essential_endpoint, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@distance_eq_div_essential_endpoint) (Realization BudgetSignature) Unit Unit where
  unitName := `CostTransport.ReciprocalMassDistance.distance_eq_div_essential_endpoint.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.ReciprocalMassDistance.Distance.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize BudgetSignature (fun _ _ budget => budget) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.ReciprocalMassDistance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "fn", "arg", "arg", "arg", "body", "fn"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Distance

namespace Stability

open _root_.CostTransport.ReciprocalMassDistance
open _root_.CostTransport.ReciprocalMomentCorrection (correction)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set Filter
open scoped ENNReal
open _root_.CostTransport.SignedResidualTailCheck (reciprocal_integrable)
open _root_.CostTransport.CarrierResidualRobustness (stable_iff_essential_gap correction_sub)

noncomputable section

private abbrev BudgetSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ budget => budget) (fun a => nomatch a)

private def rejected : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ _ => 0) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := BudgetSignature
  Law O := ∀ (Q : Measure ℝ) [IsFiniteMeasure Q] (g : ℝ → ℝ) (_hg : Integrable g Q)
      {c l q r ρ : ℝ} (_hc : 0 < c) (_hcl : c ≤ l) (_hQ : ∀ᵐ w ∂Q, c ≤ w)
      (_hq : q ∈ Icc l r) (_hTail : ∀ x : ℝ, 0 < Q (Ioi x)) (_hρ : 0 < ρ),
      (∀ e : ℝ → ℝ, Integrable e Q → (∫ w, e w ∂Q) = 0 →
        (∫ w, |e w / w| ∂Q) ≤ O.readout () () ρ → IsMinOn (correction Q (g + e)) (Icc l r) q) ↔
      (∀ e : ℝ → ℝ, Integrable e Q → (∫ w, |e w / w| ∂Q) ≤ ρ →
        IsMinOn (correction Q (g + e)) (Icc l r) q)

private noncomputable def geometricCarrier : Measure ℝ :=
  Measure.sum (fun n : ℕ => ((2⁻¹ : ℝ≥0∞)^n) • Measure.dirac ((n : ℝ)+2))

private theorem geometric_univ : geometricCarrier univ = (2 : ℝ≥0∞) := by
    rw [geometricCarrier, Measure.sum_apply _ MeasurableSet.univ]
    simp

private instance : IsFiniteMeasure geometricCarrier where
  measure_univ_lt_top := by rw [geometric_univ]; simp

private theorem geometric_lower : ∀ᵐ w ∂geometricCarrier, (2 : ℝ) ≤ w := by
  rw [geometricCarrier, Measure.ae_sum_iff]
  intro n
  rw [Measure.ae_ennreal_smul_measure_iff (pow_ne_zero n (by simp))]
  rw [ae_dirac_eq]
  exact (show (2 : ℝ) ≤ (n : ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem geometric_tails (r : ℝ) : 0 < geometricCarrier (Ioi r) := by
  obtain ⟨n, hn⟩ := exists_nat_gt r
  have hMem : (n : ℝ)+2 ∈ Ioi r := by
    change r < (n : ℝ)+2
    linarith
  have hm := Measure.le_sum (fun n : ℕ =>
    ((2⁻¹ : ℝ≥0∞)^n) • Measure.dirac ((n : ℝ)+2)) n
  have hLe := hm (Ioi r)
  rw [Measure.smul_apply, Measure.dirac_apply_of_mem hMem, smul_eq_mul, mul_one] at hLe
  exact (pos_iff_ne_zero.mpr (pow_ne_zero n (by simp))).trans_le hLe

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let Q := geometricCarrier
  have hQ : ∀ᵐ w ∂Q, (2 : ℝ) ≤ w := geometric_lower
  have hLow : ∀ᵐ w ∂Q, (1 : ℝ) ≤ w := hQ.mono fun _ hw => (by norm_num : (1 : ℝ) ≤ 2).trans hw
  have hPos : ∀ᵐ w ∂Q, 0 < w := hLow.mono fun _ hw => zero_lt_one.trans_le hw
  have hq : (1 : ℝ) ∈ Icc 1 2 := by norm_num
  have ht : (2 : ℝ) ∈ Icc 1 2 := by norm_num
  have law' := law Q (0 : ℝ → ℝ) (integrable_const 0) (c := 1) (l := 1) (q := 1)
    (r := 2) (ρ := 1) zero_lt_one le_rfl hLow hq geometric_tails zero_lt_one
  have hReadout : rejected.readout () () (1 : ℝ) = 0 := rfl
  have hZero : ∀ e : ℝ → ℝ, Integrable e Q → (∫ w, e w ∂Q) = 0 →
      (∫ w, |e w / w| ∂Q) ≤ rejected.readout () () 1 →
      IsMinOn (correction Q ((0 : ℝ → ℝ) + e)) (Icc 1 2) 1 := by
    intro e he _ hB
    rw [hReadout] at hB
    apply (stable_iff_essential_gap Q (0 : ℝ → ℝ) (integrable_const 0)
      zero_lt_one le_rfl hLow hq le_rfl).mpr (fun _ _ => by simp [correction]) e he hB
  have hOne := reciprocal_integrable Q (1 : ℝ → ℝ) (integrable_const 1) zero_lt_one hLow
  have hBudget : (∫ w, |(1 : ℝ) / w| ∂Q) ≤ 1 := by
    calc
      _ ≤ ∫ _w : ℝ, (1 : ℝ)/2 ∂Q := by
        refine integral_mono_ae hOne.abs (integrable_const _) (hQ.mono fun w hw => ?_)
        have hp : 0 < w := (by norm_num : (0 : ℝ) < 2).trans_le hw
        change |(1 : ℝ) / w| ≤ 1 / 2
        rw [abs_of_nonneg (div_nonneg zero_le_one hp.le)]
        exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hw
      _ = _ := by rw [integral_const, smul_eq_mul]; norm_num [Measure.real, Q, geometric_univ]
  have hStable := law'.mp hZero (1 : ℝ → ℝ) (integrable_const 1) hBudget ht
  change correction Q ((0 : ℝ → ℝ) + 1) 1 ≤ correction Q ((0 : ℝ → ℝ) + 1) 2 at hStable
  simp only [zero_add] at hStable
  have hGap :
      correction Q (1 : ℝ → ℝ) 1 - correction Q (1 : ℝ → ℝ) 2 = ∫ w, 1/w ∂Q := by
    rw [correction_sub Q (1 : ℝ → ℝ) (integrable_const 1) hPos (by norm_num) (by norm_num)]
    refine integral_congr_ae (hQ.mono fun w hw => ?_)
    change (1 / w) * (max (w - 1) 0 - max (w - 2) 0) = 1/w
    rw [show max (w-(1 : ℝ)) 0 = w-1 from max_eq_left (by linarith),
      max_eq_left (sub_nonneg.mpr hw)]
    ring
  have hInvPos : 0 < ∫ w, 1/w ∂Q := by
    have hp : ∀ᵐ w ∂Q, 0 < 1 / w := hPos.mono fun _ hw => one_div_pos.mpr hw
    apply (integral_pos_iff_support_of_nonneg_ae (hp.mono fun _ hw => hw.le) hOne).mpr
    have hS : Q (Function.support (fun w : ℝ => 1/w)) = Q univ := measure_congr
      (hp.mono fun w hw => by
        simp only [Function.mem_support, Set.mem_univ]
        exact eq_true hw.ne')
    rw [hS, show Q univ = 2 from geometric_univ]
    norm_num
  exact (not_le_of_gt hInvPos) (hGap ▸ sub_nonpos.mpr hStable)

def family : Registration arena (type_of% @stable_mass_zero_iff_unrestricted_of_unbounded) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@stable_mass_zero_iff_unrestricted_of_unbounded, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@stable_mass_zero_iff_unrestricted_of_unbounded)
    (Realization BudgetSignature) Unit Unit where
  unitName :=
    `CostTransport.ReciprocalMassDistance.stable_mass_zero_iff_unrestricted_of_unbounded.audit
  realizationName :=
    `Reg.D5.S3.Geometry.ProbabilityTransport.ReciprocalMassDistance.Stability.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize BudgetSignature (fun _ _ budget => budget) (fun a => nomatch a))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.ReciprocalMassDistance
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "body", "body", "body", "domain", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Stability

end Reg.D5.S3.Geometry.ProbabilityTransport.ReciprocalMassDistance
