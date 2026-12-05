import D5.S3.Weil.Mertens.IntegratedExplicit.ZeroTests.RestrictedZeroTest
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

set_option autoImplicit false

noncomputable section

open Set MeasureTheory Metric LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Weil.Mertens.IntegratedExplicit.ZeroTests.RestrictedZeroTest
open _root_.D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (actualZero)

namespace Reg.D5.S3.Weil.Mertens.IntegratedExplicit.ZeroTests.RestrictedZeroTest

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ _ u => archimedeanKernel u) (fun e => nomatch e)

def shifted : Realization signature :=
  realize signature (fun _ _ u => archimedeanKernel u + 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R :=
    let kernel : ℝ → ℝ := R.readout () ()
    ∀ {φ : ℝ → ℝ}, ContDiff ℝ 2 φ → Function.Even φ →
      tsupport φ ⊆ Ioo (-Real.log 2) (Real.log 2) →
      φ 0 = 0 → deriv φ 0 = 0 →
      IntegrableOn (fun u => (Real.exp (u / 2) - kernel u) * φ u) (Ioi 0) ∧
        HasSum (fun n : ℕ => ∫ u, Real.cos ((actualZero n).im * u) * φ u)
          (2 * ∫ u in Ioi (0 : ℝ), (Real.exp (u / 2) - kernel u) * φ u)

private theorem shifted_rejected : ¬ arena.Law shifted := by
  intro h
  have hL : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let b : ContDiffBump (0 : ℝ) :=
    ⟨Real.log 2 / 4, Real.log 2 / 2, by linarith, by linarith⟩
  let φ : ℝ → ℝ := fun u => u ^ 2 * b u
  have hc : ContDiff ℝ 2 φ :=
    (contDiff_id.pow 2).mul b.contDiff
  have he : Function.Even φ := fun u => by simp [φ, b.neg]
  have hsupp : tsupport φ ⊆ closedBall 0 b.rOut :=
    tsupport_mul_subset_right.trans (by rw [b.tsupport_eq])
  have hs : tsupport φ ⊆ Ioo (-Real.log 2) (Real.log 2) := by
    intro u hu
    have hdist := mem_closedBall.mp (hsupp hu)
    rw [Real.dist_eq, sub_zero, abs_le] at hdist
    change -(Real.log 2 / 2) ≤ u ∧ u ≤ Real.log 2 / 2 at hdist
    exact ⟨by linarith [hdist.1], by linarith [hdist.2]⟩
  have h₀ : φ 0 = 0 := by simp [φ]
  have h₀' : deriv φ 0 = 0 := by
    have hpow := (hasDerivAt_id (0 : ℝ)).pow 2
    have hb := ((b.contDiff (n := 1)).differentiable (by norm_num) (0 : ℝ)).hasDerivAt
    change deriv ((id : ℝ → ℝ) ^ 2 * (b : ℝ → ℝ)) 0 = 0
    simpa using (hpow.mul hb).deriv
  have hnonneg (u : ℝ) : 0 ≤ φ u := mul_nonneg (sq_nonneg _) (b.nonneg' u)
  have hpositive (u : ℝ) (hu : u ∈ Ioo 0 b.rOut) : 0 < φ u := by
    apply mul_pos (sq_pos_of_pos hu.1)
    apply b.pos_of_mem_ball
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hu.1]
    exact hu.2
  have hint : Integrable φ :=
    hc.continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 b.rOut)
        (subset_tsupport φ |>.trans hsupp))
  have hpos : 0 < ∫ u in Ioi (0 : ℝ), φ u := by
    have hp := intervalIntegral.intervalIntegral_pos_of_pos_on
      (hc.continuous.intervalIntegrable 0 b.rOut) hpositive b.rOut_pos
    rw [intervalIntegral.integral_of_le b.rOut_pos.le] at hp
    exact hp.trans_le (setIntegral_mono_set hint.integrableOn
      (ae_of_all _ hnonneg) (Filter.Eventually.of_forall fun _ hu => hu.1))
  have h₁ := hasSum_cosine_of_integrated_explicit_formula hc he hs h₀ h₀'
  have h₂ := (h hc he hs h₀ h₀').2
  change HasSum _ (2 * ∫ u in Ioi (0 : ℝ),
    (Real.exp (u / 2) - (archimedeanKernel u + 1)) * φ u) at h₂
  have hsum := h₁.2.unique h₂
  have heq : (fun u => (Real.exp (u / 2) - (archimedeanKernel u + 1)) * φ u) =
      fun u => (Real.exp (u / 2) - archimedeanKernel u) * φ u - φ u :=
    funext fun u => by ring
  rw [heq, integral_sub h₁.1 hint.integrableOn] at hsum
  linarith

def evidence : Registration arena (type_of% @hasSum_cosine_of_integrated_explicit_formula) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨hasSum_cosine_of_integrated_explicit_formula, shifted, shifted_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual shifted shifted_rejected
  dependence := by
    intro role
    refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
    change archimedeanKernel 0 ≠ archimedeanKernel 1
    have h₀ : archimedeanKernel 0 = 0 := by simp [archimedeanKernel]
    have h₁ : 0 < archimedeanKernel 1 := by
      apply div_pos (Real.exp_pos _)
      exact sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
    rw [h₀]
    exact h₁.ne

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hasSum_cosine_of_integrated_explicit_formula) (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Weil.Mertens.IntegratedExplicit.ZeroTests.RestrictedZeroTest.hasSum_cosine_of_integrated_explicit_formula.__information_unit
  realizationName := `Reg.D5.S3.Weil.Mertens.IntegratedExplicit.ZeroTests.RestrictedZeroTest.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ u => archimedeanKernel u) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Weil.Mertens.IntegratedExplicit.ZeroTests.RestrictedZeroTest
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

end Reg.D5.S3.Weil.Mertens.IntegratedExplicit.ZeroTests.RestrictedZeroTest
