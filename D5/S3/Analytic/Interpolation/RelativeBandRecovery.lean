/- GID: D5/S3/Analytic/Interpolation/RelativeBandRecovery
   generality: G
   mirror-B: D5/B/S3/Analytic/Interpolation/RelativeBandRecovery
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Transferring mass between two bands preserves fixed relative measure bounds. -/

import D5.S3.Analytic.Interpolation.FirstTransitionStability
import Mathlib.MeasureTheory.Measure.Sub

/-!
# Mass transfer between two separated sector-time bands

A difference of normalized restrictions gives an exact strict-tail discrepancy on
a gap and a survival error bounded by the spread of the kernel on both bands.
-/

open MeasureTheory Set
open scoped ENNReal

namespace D5.S3.Analytic.Interpolation.RelativeBandRecovery

open D5.S3.Analytic.Interpolation.FirstTransitionStability

set_option autoImplicit false

noncomputable section

/-- The greatest kernel swing for ordered positive times occurs at the smaller time. -/
theorem survivalKernel_swing {a l r t : ℝ}
    (ha : 0 < a) (hal : a ≤ l) (hlr : l ≤ r) (ht : 0 ≤ t) :
    0 ≤ max (1 - t / r) 0 - max (1 - t / l) 0 ∧
      max (1 - t / r) 0 - max (1 - t / l) 0 ≤ (r - l) / r := by
  have hl : 0 < l := ha.trans_le hal
  have hr : 0 < r := hl.trans_le hlr
  have hmono : max (1 - t / l) 0 ≤ max (1 - t / r) 0 := by
    exact max_le_max (sub_le_sub_left (div_le_div_of_nonneg_left ht hl hlr) 1) le_rfl
  refine ⟨sub_nonneg.mpr hmono, ?_⟩
  by_cases htl : t ≤ l
  · rw [max_eq_left (sub_nonneg.mpr ((div_le_one hl).2 htl)),
        max_eq_left (sub_nonneg.mpr ((div_le_one hr).2 (htl.trans hlr)))]
    have hl' : t / l ≤ 1 := (div_le_one hl).2 htl
    calc
      1 - t / r - (1 - t / l) = (t / l) * ((r - l) / r) := by field_simp; ring
      _ ≤ (r - l) / r := by
        simpa only [one_mul] using
          mul_le_mul_of_nonneg_right hl' (div_nonneg (sub_nonneg.mpr hlr) hr.le)
  · rw [max_eq_right (sub_nonpos.mpr (one_le_div hl |>.2 (le_of_not_ge htl)))]
    have hmain : 1 - t / r ≤ (r - l) / r := by
      rw [sub_div, div_self hr.ne']
      exact sub_le_sub_left (div_le_div_of_nonneg_right (le_of_not_ge htl) hr.le) 1
    simpa only [sub_zero] using max_le hmain (div_nonneg (sub_nonneg.mpr hlr) hr.le)

private theorem survivalIntegrable {a b : ℝ} (ha : 0 < a) (μ : Measure (Icc a b))
    [IsFiniteMeasure μ] {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun x : Icc a b => max (1 - t / x.1) 0) μ := by
  have hMeas : Measurable (fun x : Icc a b => max (1 - t / x.1) 0) :=
    (measurable_const.sub (measurable_const.div measurable_subtype_coe)).max measurable_const
  refine Integrable.of_bound hMeas.aestronglyMeasurable 1 (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
  exact max_le (sub_le_self _ (div_nonneg ht (ha.trans_le x.2.1).le)) zero_le_one

private theorem survivalBand {a b l r t : ℝ} (ha : 0 < a) (hal : a ≤ l)
    (ht : 0 ≤ t) (μ : Measure (Icc a b)) [IsProbabilityMeasure μ]
    (hsupport : ∀ᵐ x ∂μ, x.1 ∈ Icc l r) :
    max (1 - t / l) 0 ≤ survival μ t ∧ survival μ t ≤ max (1 - t / r) 0 := by
  have hInt := survivalIntegrable ha μ ht
  constructor
  · simpa only [survival, integral_const, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_smul] using
      integral_mono_ae (integrable_const (max (1 - t / l) 0)) hInt (by
        filter_upwards [hsupport] with x hx
        exact sub_nonneg.mp (survivalKernel_swing ha hal hx.1 ht).1)
  · simpa only [survival, integral_const, Measure.real_def, measure_univ,
      ENNReal.toReal_one, one_smul] using
      integral_mono_ae hInt (integrable_const (max (1 - t / r) 0)) (by
        filter_upwards [hsupport] with x hx
        exact sub_nonneg.mp (survivalKernel_swing ha x.2.1 hx.2 ht).1)

/-- Moving mass between two ordered bands preserves relative measure bounds and
gives the transferred mass as the strict-tail discrepancy on the gap. -/
theorem exists_relative_recovery_law_of_separated_bands {a b l₁ l₂ r₁ r₂ m : ℝ}
    (ha : 0 < a) (hLR : l₂ ≤ r₁)
    (hm : 0 ≤ m) (Q left right : Measure (Icc a b))
    [IsProbabilityMeasure Q] [IsProbabilityMeasure left] [IsProbabilityMeasure right]
    {η : ℝ≥0∞} (hη : η ≠ ∞)
    (hL : ENNReal.ofReal m • left ≤ min η 1 • Q)
    (hR : ENNReal.ofReal m • right ≤ η • Q)
    (hLSupport : ∀ᵐ x ∂left, x.1 ∈ Icc l₁ l₂)
    (hRSupport : ∀ᵐ x ∂right, x.1 ∈ Icc r₁ r₂) :
    ∃ A : Measure (Icc a b),
      A = Q - ENNReal.ofReal m • left + ENNReal.ofReal m • right ∧
      IsProbabilityMeasure A ∧ (1 - η) • Q ≤ A ∧ A ≤ (1 + η) • Q ∧
      (∀ f : Icc a b → ℝ, Integrable f Q →
        (∫ x, f x ∂A) - (∫ x, f x ∂Q) =
          m * ((∫ x, f x ∂right) - (∫ x, f x ∂left))) ∧
      (∀ t ≥ 0,
        let K := fun w : ℝ => max (1 - t / w) 0
        let lo := max a l₁
        let hi := min b r₂
        m * (K r₁ - K l₂) ≤ survival A t - survival Q t ∧
        survival A t - survival Q t ≤ m * (K hi - K lo) ∧
        survival A t - survival Q t ≤ m * ((hi - lo) / hi)) ∧
      ∀ t ∈ Ico l₂ r₁, tail A t - tail Q t = m := by
  let lo := max a l₁
  let hi := min b r₂
  have hLS : ∀ᵐ x ∂left, x.1 ∈ Icc lo l₂ :=
    hLSupport.mono fun x hx => ⟨max_le x.2.1 hx.1, hx.2⟩
  have hRS : ∀ᵐ x ∂right, x.1 ∈ Icc r₁ hi :=
    hRSupport.mono fun x hx => ⟨hx.1, le_min x.2.2 hx.2⟩
  have hLL : lo ≤ l₂ := by
    obtain ⟨_, hx⟩ := hLS.exists
    exact hx.1.trans hx.2
  have hRR : r₁ ≤ hi := by
    obtain ⟨_, hx⟩ := hRS.exists
    exact hx.1.trans hx.2
  let P := ENNReal.ofReal m • left
  let N := ENNReal.ofReal m • right
  have hPQ : P ≤ Q := by
    refine hL.trans ?_
    intro s
    rw [Measure.smul_apply, smul_eq_mul]
    exact mul_le_of_le_one_left' (min_le_right _ _)
  let _ : IsFiniteMeasure P := isFiniteMeasure_of_le Q hPQ
  let C := Q - P
  have hC : C + P = Q := Measure.sub_add_cancel_of_le hPQ
  have hCQ : C ≤ Q := by
    rw [← hC]
    exact Measure.le_add_right le_rfl
  have hLow : (1 - η) • Q ≤ C := by
    by_cases hηone : η ≤ 1
    · have hL' : P ≤ η • Q := by simpa only [min_eq_left hηone] using hL
      apply Measure.le_of_add_le_add_left (μ := P)
      calc
        P + (1 - η) • Q ≤ η • Q + (1 - η) • Q := add_le_add_left hL' _
        _ = Q := by rw [← add_smul, add_comm η, tsub_add_cancel_of_le hηone, one_smul]
        _ = P + C := by rw [add_comm P, hC]
    · rw [tsub_eq_zero_of_le (le_of_not_ge hηone), zero_smul]
      exact C.zero_le
  have hPtotal : P univ = N univ := by
    simp [P, N, Measure.smul_apply]
  have hProb : IsProbabilityMeasure (C + N) := by
    apply isProbabilityMeasure_iff.2
    rw [Measure.add_apply, ← hPtotal, ← Measure.add_apply, hC]
    exact measure_univ
  have hUpper : C + N ≤ (1 + η) • Q := by
    rw [add_smul, one_smul]
    exact add_le_add hCQ hR
  have hRead (f : Icc a b → ℝ) (hf : Integrable f Q) :
      (∫ x, f x ∂(C + N)) - (∫ x, f x ∂Q) =
        m * ((∫ x, f x ∂right) - (∫ x, f x ∂left)) := by
    have hCInt := hf.mono_measure hCQ
    have hPInt := hf.mono_measure hPQ
    have hNInt := (hf.smul_measure hη).mono_measure hR
    rw [integral_add_measure hCInt hNInt, ← hC, integral_add_measure hCInt hPInt]
    rw [show (∫ x, f x ∂N) = m * ∫ x, f x ∂right by
        change (∫ x, f x ∂(ENNReal.ofReal m • right)) = _
        rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hm],
      show (∫ x, f x ∂P) = m * ∫ x, f x ∂left by
        change (∫ x, f x ∂(ENNReal.ofReal m • left)) = _
        rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal hm]]
    ring
  refine ⟨C + N, rfl, hProb, hLow.trans (Measure.le_add_right le_rfl), hUpper, hRead, ?_, ?_⟩
  · intro t ht
    have hEq := hRead (fun x => max (1 - t / x.1) 0) (survivalIntegrable ha Q ht)
    change survival (C + N) t - survival Q t = m * (survival right t - survival left t) at hEq
    dsimp only
    rw [hEq]
    have haLo : a ≤ lo := le_max_left _ _
    have hLeft := survivalBand ha haLo ht left hLS
    have har : a ≤ r₁ := haLo.trans (hLL.trans hLR)
    have hRight := survivalBand ha har ht right hRS
    have hSpan := (survivalKernel_swing ha haLo (hLL.trans (hLR.trans hRR)) ht).2
    exact ⟨mul_le_mul_of_nonneg_left (by linarith [hRight.1, hLeft.2]) hm,
      mul_le_mul_of_nonneg_left (by linarith [hLeft.1, hRight.2]) hm,
      mul_le_mul_of_nonneg_left (by linarith [hLeft.1, hRight.2]) hm⟩
  · intro t ht
    have hlstep : (fun x : Icc a b => step t x.1) =ᵐ[left] fun _ => 0 := by
      filter_upwards [hLSupport] with x hx
      simp [step, not_lt_of_ge (hx.2.trans ht.1)]
    have hrstep : (fun x : Icc a b => step t x.1) =ᵐ[right] fun _ => 1 := by
      filter_upwards [hRSupport] with x hx
      simp [step, ht.2.trans_le hx.1]
    have hStep : Integrable (fun x : Icc a b => step t x.1) Q :=
      Integrable.of_bound (measurable_step measurable_const measurable_subtype_coe).aestronglyMeasurable
        1 (ae_of_all _ fun x => by
          rw [Real.norm_eq_abs, abs_of_nonneg (step_nonneg _ _)]
          exact step_le_one _ _)
    rw [tail, tail, hRead _ hStep, integral_congr_ae hrstep,
      integral_congr_ae hlstep]
    simp

end

end D5.S3.Analytic.Interpolation.RelativeBandRecovery
