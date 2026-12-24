import D5.S3.Geometry.ProbabilityTransport.OrdinaryMassRobustness
import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration

/-! The lower inequality for the compensating slope uses the perturbation budget. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.OrdinaryMassRobustness

open _root_.CostTransport.OrdinaryMassRobustness
open _root_.CostTransport.ReciprocalMomentCorrection (correction)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory Set Filter
open scoped Classical

noncomputable section

private abbrev BudgetSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ budget => budget) (fun a => nomatch a)

private def rejected : Realization BudgetSignature :=
  realize BudgetSignature (fun _ _ _ => 1) (fun a => nomatch a)

private abbrev arena : Arena where
  signature := BudgetSignature
  Law O := ∀
      (Q : Measure ℝ) [IsFiniteMeasure Q] [NeZero Q] (g : ℝ → ℝ) (_hg : Integrable g Q)
      {c l q r ρ : ℝ} (_hc : 0 < c) (_hcl : c ≤ l) (_hQ : ∀ᵐ w ∂Q, c ≤ w)
      (_hq : q ∈ Icc l r) (_hρ : 0 < ρ),
      (∀ e : ℝ → ℝ, Integrable e Q → (∫ w, e w ∂Q) = 0 →
        (∫ w, |e w / w| ∂Q) ≤ ρ → IsMinOn (correction Q (g + e)) (Icc l r) q) ↔
      ∀ t ∈ Icc l r,
        let F (w : ℝ) := max (w-q) 0 - max (w-t) 0
        let D := correction Q g t - correction Q g q
        0 ≤ D ∧ essSup (fun w => (F w-D/(O.readout () () ρ))/w) Q ≤
          essInf (fun w => (F w+D/ρ)/w) Q

private theorem rejected_law : ¬ arena.Law rejected := by
  intro law
  let Q : Measure ℝ := Measure.dirac 1 + Measure.dirac 3
  have hNonzero : Q ≠ 0 := by
    intro hh
    have h := congrArg (fun μ : Measure ℝ => μ univ) hh
    norm_num [Q] at h
  let : NeZero Q := ⟨hNonzero⟩
  let g : ℝ → ℝ := fun _ => -3
  let e (w : ℝ) := 6*(w-2)
  have hQ : ∀ᵐ w ∂Q, (1 : ℝ) ≤ w := by norm_num [Q, ae_add_measure_iff, ae_dirac_eq]
  have hq : (1 : ℝ) ∈ Icc 1 2 := by norm_num
  have ht : (2 : ℝ) ∈ Icc 1 2 := by norm_num
  have integrate (f : ℝ → ℝ) : (∫ w, f w ∂Q) = f 1 + f 3 := by
    change (∫ w, f w ∂(Measure.dirac 1 + Measure.dirac 3)) = _
    rw [integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp))]
    simp [integral_dirac]
  have he : Integrable e Q :=
    integrable_add_measure.mpr ⟨integrable_dirac (by simp), integrable_dirac (by simp)⟩
  have hz : (∫ w, e w ∂Q) = 0 := by rw [integrate]; norm_num [e]
  have hb : (∫ w, |e w / w| ∂Q) ≤ 8 := by rw [integrate]; norm_num [e]
  have budgetLaw := law Q g (integrable_const _) (c := 1) (l := 1) (q := 1) (r := 2)
    (ρ := 8) zero_lt_one le_rfl hQ hq (by norm_num)
  have hReadout : rejected.readout () () (8 : ℝ) = 1 := rfl
  have hGap (t : ℝ) (ht : t ∈ Icc (1 : ℝ) 2) : correction Q g t - correction Q g 1 = t-1 := by
    unfold correction
    rw [integrate, integrate]
    have ht1 : max (1 - t/1) 0 = 0 := max_eq_right (by linarith [ht.1])
    have ht3 : max (1 - t/3) 0 = 1-t/3 := max_eq_left (by linarith [ht.2])
    rw [ht1, ht3]
    norm_num [g]
    ring
  have hCompare : ∀ t ∈ Icc (1 : ℝ) 2,
      let F (w : ℝ) := max (w-1) 0 - max (w-t) 0
      let D := correction Q g t - correction Q g 1
      0 ≤ D ∧ essSup (fun w => (F w-D/(rejected.readout () () 8))/w) Q ≤
        essInf (fun w => (F w+D/8)/w) Q := by
    intro t ht
    let F (w : ℝ) := max (w-1) 0 - max (w-t) 0
    have hDiff (w : ℝ) : 0 ≤ F w ∧ F w ≤ t-1 := by
      have hA : 0 ≤ F w :=
        sub_nonneg.mpr (max_le_max_right 0 (sub_le_sub_left ht.1 w))
      have hb := abs_max_sub_max_le_abs (w-1) (w-t) (0 : ℝ)
      rw [show w-1-(w-t) = t-1 by ring, abs_of_nonneg (sub_nonneg.mpr ht.1)] at hb
      exact ⟨hA, (le_abs_self _).trans hb⟩
    dsimp only
    rw [hReadout, hGap t ht]
    simp only [div_one]
    refine ⟨sub_nonneg.mpr ht.1, le_trans (b := 0) ?_ ?_⟩
    · have hLower (w : ℝ) : -(t-1) ≤ F w-(t-1) := by linarith [(hDiff w).1]
      exact essSup_le_of_ae_le 0
        (hQ.mono fun w hw => div_nonpos_of_nonpos_of_nonneg
          (sub_nonpos.mpr (hDiff w).2) (zero_le_one.trans hw))
        (isCoboundedUnder_le_of_eventually_le _ (x := -(t-1)) (hQ.mono fun w hw => by
          apply (le_div_iff₀ (zero_lt_one.trans_le hw)).mpr
          have h := mul_le_mul_of_nonpos_left hw (neg_nonpos.mpr (sub_nonneg.mpr ht.1))
          linarith [hLower w]))
    · exact le_essInf_of_ae_le 0
        (hQ.mono fun w hw => div_nonneg
          (add_nonneg (hDiff w).1 (by linarith [ht.1])) (zero_le_one.trans hw))
        (isCoboundedUnder_ge_of_eventually_le _ (x := 2) (hQ.mono fun w hw => by
          apply (div_le_iff₀ (zero_lt_one.trans_le hw)).mpr
          linarith [(hDiff w).2, ht.2]))
  have bad := budgetLaw.mpr hCompare e he hz hb ht
  change correction Q (g + e) 1 ≤ correction Q (g + e) 2 at bad
  unfold correction at bad
  rw [integrate, integrate] at bad
  norm_num [Pi.add_apply, g, e] at bad

def family : Registration arena (type_of% @stable_iff_mass_interval) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@stable_iff_mass_interval, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@stable_iff_mass_interval) (Realization BudgetSignature) Unit Unit where
  unitName := `CostTransport.OrdinaryMassRobustness.stable_iff_mass_interval.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.OrdinaryMassRobustness.family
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
    owner := `D5.S3.Geometry.ProbabilityTransport.OrdinaryMassRobustness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "body", "body", "body", "body", "arg", "fn", "arg", "fn",
        "arg", "body", "fn", "arg", "arg", "arg"]
      stateBinder := 9
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.OrdinaryMassRobustness
