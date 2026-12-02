import D5.S3.Weil.Analytic.NymanMellinArithmetic
import D5.S3.Weil.ZetaBridge.AlternatingZetaContinuation
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.MeasureTheory.Measure.OpenPos
import Reg.Support.SingleDependentReadout

/-! The Mellin identification observes logarithmic transport, and its norm law
observes the squared norm of the actual residual. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Weil.Analytic.NymanMellinArithmetic

namespace MellinLimit

open scoped FourierTransform
open Set
open LeanInformationAudit
open _root_.D5.S3.Weil.Analytic.NymanMellinArithmetic (continuousSynthesis mellinSymbol actual_mellin_limit)
open _root_.D5.S3.Weil.Analytic.NymanMellinL2 (logarithmicEquiv)
open _root_.D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance (Carrier target target_norm_sq)
open _root_.D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct (positiveMeasure)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

open Complex MeasureTheory
open _root_.D5.S3.Weil.ZetaBridge.AlternatingZetaContinuation
  (riemannZeta_ne_zero_of_real_mem_Ioo)


private def vertical (σ t : ℝ) : ℂ := (σ : ℂ) + (t : ℂ) * I

private theorem continuous_vertical (σ : ℝ) : Continuous (vertical σ) :=
  continuous_const.add (Complex.continuous_ofReal.mul continuous_const)

private theorem vertical_ne_one {σ : ℝ} (h : σ ≠ 1) (t : ℝ) : vertical σ t ≠ 1 := by
  intro ht
  have hre := congrArg Complex.re ht
  exact h (by simpa [vertical, Complex.add_re, Complex.mul_re] using hre)

private theorem vertical_ne_zero {σ : ℝ} (h : σ ≠ 0) (t : ℝ) : vertical σ t ≠ 0 := by
  intro ht
  have hre := congrArg Complex.re ht
  exact h (by simpa [vertical, Complex.add_re, Complex.mul_re] using hre)

private theorem continuous_zeta_vertical {σ : ℝ} (h : σ ≠ 1) :
    Continuous (fun t => riemannZeta (vertical σ t)) :=
  continuous_iff_continuousAt.mpr fun t =>
    (differentiableAt_riemannZeta (vertical_ne_one h t)).continuousAt.comp
      (continuous_vertical σ).continuousAt

private def symbol (t : ℝ) : ℂ :=
  -riemannZeta (vertical (3/8) t) / vertical (3/8) t *
    (riemannZeta (vertical (5/8) t))⁻¹

private theorem symbol_at_zero_ne_zero : symbol 0 ≠ 0 := by
  have hzeta (σ : ℝ) (h₀ : 0 < σ) (h₁ : σ < 1) :
      riemannZeta (vertical σ 0) ≠ 0 := by
    simpa [vertical] using riemannZeta_ne_zero_of_real_mem_Ioo σ h₀ h₁
  exact mul_ne_zero
    (div_ne_zero (neg_ne_zero.mpr (hzeta (3/8) (by norm_num) (by norm_num)))
      (vertical_ne_zero (by norm_num) _))
    (inv_ne_zero (hzeta (5/8) (by norm_num) (by norm_num)))

private theorem continuous_symbol
    (hUpper : ∀ t, riemannZeta (vertical (5/8) t) ≠ 0) : Continuous symbol :=
  ((continuous_zeta_vertical (by norm_num : (3/8 : ℝ) ≠ 1)).neg.div
    (continuous_vertical _) (vertical_ne_zero (by norm_num))).mul
    ((continuous_zeta_vertical (by norm_num : (5/8 : ℝ) ≠ 1)).inv₀ hUpper)

private theorem erased_symbol_false
    (hUpper : ∀ t, riemannZeta (vertical (5/8) t) ≠ 0) :
    ¬ (symbol =ᵐ[(volume : Measure ℝ)] fun _ => 0) := by
  intro h
  have h' := Measure.eq_of_ae_eq h (continuous_symbol hUpper) continuous_const
  exact symbol_at_zero_ne_zero (congrFun h' 0)


private theorem upper_nonvanishing (t : ℝ) :
    riemannZeta (vertical (5/8) t) ≠ 0 := by
  intro hz
  have hre : (vertical (5/8) t).re = 5/8 := by
    simp [vertical, Complex.add_re, Complex.mul_re]
  have htrivial : ¬ ∃ n : ℕ, vertical (5/8) t = -2 * (n + 1) := by
    rintro ⟨n, hn⟩
    have h := congrArg Complex.re hn
    simp [hre, Complex.mul_re, Complex.add_re] at h
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := riemannHypothesis _ hz htrivial (vertical_ne_one (by norm_num) t)
  rw [hre] at h
  norm_num at h

private abbrev FourierSpace := Lp ℂ 2 (volume : Measure ℝ)

private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Carrier) (fun _ => FourierSpace)

private def actual : Realization signature :=
  realize signature (fun _ _ f => logarithmicEquiv f) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {e k : ℝ}, 0 < e → e ≤ 1 / 4 → 0 ≤ k → k ≤ 1 → (k + 1) * e < 1 / 2 →
    ∃ hmem : MemLp (continuousSynthesis e k) 2 positiveMeasure,
      ∀ᵐ t ∂(volume : Measure ℝ),
        (𝓕 (R.readout () () (hmem.toLp (continuousSynthesis e k))) : FourierSpace)
          (-t / (2 * Real.pi)) = mellinSymbol e k t

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, hzero⟩ := h (e := 1/8) (k := 0) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
  change ∀ᵐ t ∂(volume : Measure ℝ),
    (𝓕 (0 : FourierSpace) : FourierSpace) (-t / (2 * Real.pi)) = mellinSymbol (1/8) 0 t at hzero
  change ∀ᵐ t ∂(volume : Measure ℝ),
    ((Lp.fourierTransformₗᵢ ℝ ℂ) 0) (-t / (2 * Real.pi)) = mellinSymbol (1/8) 0 t at hzero
  rw [(Lp.fourierTransformₗᵢ ℝ ℂ).map_zero] at hzero
  let a : ℝ := -(2 * Real.pi)⁻¹
  have ha : a ≠ 0 := neg_ne_zero.mpr (inv_ne_zero (by positivity))
  have hscaled := (Measure.quasiMeasurePreserving_smul (E := ℝ) volume ha).ae
    (Lp.coeFn_zero (E := ℂ) (p := 2) (μ := (volume : Measure ℝ)))
  apply erased_symbol_false upper_nonvanishing
  filter_upwards [hzero, hscaled] with t ht hscaled
  have harg : a • t = -t / (2 * Real.pi) := by
    simp [a, smul_eq_mul, div_eq_mul_inv, mul_comm]
  change (0 : FourierSpace) (a • t) = 0 at hscaled
  rw [harg, ht] at hscaled
  change -riemannZeta (vertical (1/2 + (0-1)*(1/8)) t) /
    vertical (1/2 + (0-1)*(1/8)) t *
      (riemannZeta (vertical (1/2 + (0+1)*(1/8)) t))⁻¹ = 0 at hscaled
  have hLower : (1/2 + (0-1)*(1/8) : ℝ) = 3/8 := by norm_num
  have hUpper : (1/2 + (0+1)*(1/8) : ℝ) = 5/8 := by norm_num
  rw [hLower, hUpper] at hscaled
  exact hscaled

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, target, ?_⟩
  change logarithmicEquiv (0 : Carrier) ≠ logarithmicEquiv target
  intro h
  have he := logarithmicEquiv.injective h
  have htarget := target_norm_sq
  rw [← he] at htarget
  norm_num at htarget

def family : Registration arena (type_of% @actual_mellin_limit) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@actual_mellin_limit, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actual_mellin_limit) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.Analytic.NymanMellinArithmetic.actual_mellin_limit.audit
  realizationName := `Reg.D5.S3.Weil.Analytic.NymanMellinArithmetic.MellinLimit.family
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
    owner := `D5.S3.Weil.Analytic.NymanMellinArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body",
        "fn", "arg", "body", "fn", "arg", "fn", "arg", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MellinLimit

namespace ResidualNorm

open Complex MeasureTheory LeanInformationAudit
open _root_.D5.S3.Weil.Analytic.NymanMellinArithmetic (continuousSynthesis mellinSymbol arithmetic_residual_norm_sq)
open _root_.D5.S3.Weil.Analytic.NymanCompletionFactorError (mellinMeasure)
open _root_.D5.S3.Observer.Hilbert.NymanBeurlingFiniteGramDistance (Carrier target target_norm_sq)
open _root_.D5.S3.Constants.InnerProducts.FractionalReciprocalInnerProduct (positiveMeasure)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily


private abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => Carrier) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ f => ‖f‖ ^ 2) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => -1) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law R := ∀ {e k : ℝ}, 0 < e → e ≤ 1 / 4 → 0 ≤ k → k ≤ 1 → (k + 1) * e < 1 / 2 →
    ∃ hmem : MemLp (continuousSynthesis e k) 2 positiveMeasure,
      R.readout () () (hmem.toLp (continuousSynthesis e k) + target) =
        ∫ t, ‖1 / ((((1 / 2 + 0 : ℝ) : ℂ)) + (t : ℂ) * I) + mellinSymbol e k t‖ ^ 2
          ∂mellinMeasure

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨_, hbad⟩ := h (e := 1/8) (k := 0) (by norm_num) (by norm_num) le_rfl (by norm_num) (by norm_num)
  change (-1 : ℝ) = ∫ t, ‖1 / ((((1 / 2 + 0 : ℝ) : ℂ)) + (t : ℂ) * I) +
    mellinSymbol (1/8) 0 t‖ ^ 2 ∂mellinMeasure at hbad
  have hnonneg : (0 : ℝ) ≤ -1 := hbad.symm ▸ integral_nonneg fun _ => sq_nonneg _
  norm_num at hnonneg

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), 0, target, ?_⟩
  change ‖(0 : Carrier)‖ ^ 2 ≠ ‖target‖ ^ 2
  simp [target_norm_sq]

def family : Registration arena (type_of% @arithmetic_residual_norm_sq) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@arithmetic_residual_norm_sq, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@arithmetic_residual_norm_sq) (Realization signature) Unit Unit where
  unitName := `D5.S3.Weil.Analytic.NymanMellinArithmetic.arithmetic_residual_norm_sq.audit
  realizationName := `Reg.D5.S3.Weil.Analytic.NymanMellinArithmetic.ResidualNorm.family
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
    owner := `D5.S3.Weil.Analytic.NymanMellinArithmetic
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end ResidualNorm

end Reg.D5.S3.Weil.Analytic.NymanMellinArithmetic
