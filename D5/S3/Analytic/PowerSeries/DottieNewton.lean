/- GID: D5/S3/Analytic/PowerSeries/DottieNewton
   generality: I
   mirror-B: D5/B/S3/Analytic/PowerSeries/DottieNewton
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact Newton error and sharp interval bounds for the cosine fixed point. -/

import D5.S3.Analytic.PowerSeries.DottieIteration
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Newton iteration for the cosine fixed point on the closed unit interval. -/

open Filter Set Topology

noncomputable section

namespace D5.S3.Analytic.PowerSeries.DottieNewton

/-- The Newton step for the residual `x - cos x`. -/
def newton (x : ℝ) : ℝ := x - (x - Real.cos x) / (1 + Real.sin x)

private def numerator (α x : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..1, t * Real.cos (α + t * (x - α))

/-- The weighted quadratic error coefficient, defined also at the root. -/
def errorFactor (α x : ℝ) : ℝ := numerator α x / (1 + Real.sin x)

private lemma cos_pos_unit {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : 0 < Real.cos x :=
  Real.cos_pos_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_gt_three],
    by linarith [hx.2, Real.pi_gt_three]⟩

private lemma denom_ge_one {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    1 ≤ 1 + Real.sin x := by
  have := Real.sin_nonneg_of_nonneg_of_le_pi hx.1 (by linarith [hx.2, Real.pi_gt_three])
  linarith

private lemma cos_anti_unit : StrictAntiOn Real.cos (Icc (0 : ℝ) 1) :=
  Real.strictAntiOn_cos.mono fun _ hx => ⟨hx.1, by linarith [hx.2, Real.pi_gt_three]⟩

private lemma segment_mem_unit {α x t : ℝ} (ha : α ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) :
    α + t * (x - α) ∈ Icc (0 : ℝ) 1 := by
  constructor
  · nlinarith [mul_nonneg ht.1 hx.1, mul_nonneg (sub_nonneg.mpr ht.2) ha.1]
  · nlinarith [mul_nonneg ht.1 (sub_nonneg.mpr hx.2),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ha.2)]

private lemma numerator_pos {α x : ℝ} (ha : α ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 < numerator α x := by
  apply intervalIntegral.intervalIntegral_pos_of_pos_on
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  · intro t ht
    exact mul_pos ht.1 (cos_pos_unit (segment_mem_unit ha hx ⟨ht.1.le, ht.2.le⟩))
  · norm_num

private lemma factor_pos {α x : ℝ} (ha : α ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Icc (0 : ℝ) 1) : 0 < errorFactor α x :=
  div_pos (numerator_pos ha hx) (zero_lt_one.trans_le (denom_ge_one hx))

private lemma factor_le_half (α : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    errorFactor α x ≤ 1 / 2 := by
  have h : numerator α x ≤ 1 / 2 := by
    calc
      numerator α x ≤ ∫ t in (0 : ℝ)..1, t := by
        apply intervalIntegral.integral_mono_on zero_le_one
          (Continuous.intervalIntegrable (by fun_prop) _ _)
          (continuous_id.intervalIntegrable _ _)
        intro t ht
        exact mul_le_of_le_one_right ht.1 (Real.cos_le_one _)
      _ = 1 / 2 := by rw [integral_id]; norm_num
  apply (div_le_iff₀ (zero_lt_one.trans_le (denom_ge_one hx))).mpr
  linarith [denom_ge_one hx]

private lemma factor_strictAnti {α : ℝ} (ha : α ∈ Icc (0 : ℝ) 1) :
    StrictAntiOn (errorFactor α) (Icc 0 1) := by
  intro x hx y hy hxy
  have hp (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (ht0 : 0 < t) :
      t * Real.cos (α + t * (y - α)) < t * Real.cos (α + t * (x - α)) := by
    apply mul_lt_mul_of_pos_left
      (cos_anti_unit (segment_mem_unit ha hx ht) (segment_mem_unit ha hy ht) _) ht0
    nlinarith [mul_pos ht0 (sub_pos.mpr hxy)]
  have hn : numerator α y < numerator α x := by
    apply intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one (by fun_prop) (by fun_prop)
    · intro t ht
      exact (hp t ⟨ht.1.le, ht.2⟩ ht.1).le
    · exact ⟨1, by simp, hp 1 (by simp) zero_lt_one⟩
  have hs : Real.sin x < Real.sin y := Real.strictMonoOn_sin
    ⟨by linarith [hx.1, Real.pi_gt_three], by linarith [hx.2, Real.pi_gt_three]⟩
    ⟨by linarith [hy.1, Real.pi_gt_three], by linarith [hy.2, Real.pi_gt_three]⟩ hxy
  unfold errorFactor
  calc
    numerator α y / (1 + Real.sin y) < numerator α x / (1 + Real.sin y) :=
      div_lt_div_of_pos_right hn (zero_lt_one.trans_le (denom_ge_one hy))
    _ ≤ numerator α x / (1 + Real.sin x) :=
      div_le_div_of_nonneg_left (numerator_pos ha hx).le
        (zero_lt_one.trans_le (denom_ge_one hx)) (by linarith)

private lemma factor_continuous (α : ℝ) : ContinuousOn (errorFactor α) (Icc 0 1) := by
  have hn : Continuous (numerator α) := by
    change Continuous (fun x : ℝ => ∫ t in (0 : ℝ)..1, t * Real.cos (α + t * (x - α)))
    simp only [intervalIntegral.integral_of_le (zero_le_one : (0 : ℝ) ≤ 1),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    exact continuous_parametric_integral_of_continuous (by fun_prop) isCompact_Icc
  exact hn.continuousOn.div (by fun_prop)
    fun x hx => (zero_lt_one.trans_le (denom_ge_one hx)).ne'

private lemma exact_error {α : ℝ} (hc : Real.cos α = α) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    newton x - α = errorFactor α x * (x - α)^2 := by
  let p := fun t : ℝ => α + t * (x - α)
  let g := fun t : ℝ => (p t - α) * Real.sin (p t) + Real.cos (p t)
  have hd (t : ℝ) : HasDerivAt p (x - α) t := by
    simpa [p] using ((hasDerivAt_id t).mul_const (x - α)).const_add α
  have hg (t : ℝ) : HasDerivAt g ((x - α)^2 * (t * Real.cos (p t))) t := by
    have h := (((hd t).sub_const α).mul ((Real.hasDerivAt_sin (p t)).comp t (hd t))).add
      ((Real.hasDerivAt_cos (p t)).comp t (hd t))
    change HasDerivAt g _ t at h
    convert h using 1
    simp only [Function.comp_apply]
    dsimp [p]
    ring
  have hi := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := 0) (b := 1) (fun t _ => hg t)
    (Continuous.intervalIntegrable (by fun_prop) _ _)
  rw [intervalIntegral.integral_const_mul] at hi
  have he : (x - α)^2 * numerator α x =
      (x - α) * Real.sin x + Real.cos x - α := by
    simpa [numerator, g, p, hc] using hi
  unfold newton errorFactor
  field_simp [(zero_lt_one.trans_le (denom_ge_one hx)).ne']
  linarith

private lemma factor_at_root {α : ℝ} (hc : Real.cos α = α) :
    errorFactor α α = α / (2 * (1 + Real.sin α)) := by
  simp only [errorFactor, numerator, sub_self, mul_zero, add_zero, hc,
    intervalIntegral.integral_mul_const, integral_id]
  norm_num
  rw [← div_div]
  ring

private lemma newton_zero : newton 0 = 1 := by simp [newton]

private lemma newton_root {α : ℝ} (hc : Real.cos α = α) : newton α = α := by
  simp [newton, hc]

private lemma newton_right_lt {α x : ℝ} (ha : α ∈ Icc (0 : ℝ) 1)
    (hc : Real.cos α = α) (hx : x ∈ Icc (0 : ℝ) 1) (hlt : α < x) : newton x < x := by
  have hcos := cos_anti_unit ha hx hlt
  rw [hc] at hcos
  exact sub_lt_self _ (div_pos (by linarith) (zero_lt_one.trans_le (denom_ge_one hx)))

private lemma newton_continuous : ContinuousOn newton (Icc 0 1) :=
  continuousOn_id.sub ((continuous_id.sub Real.continuous_cos).continuousOn.div
    (by fun_prop) fun x hx => (zero_lt_one.trans_le (denom_ge_one hx)).ne')

/-- The exact error and optimal quadratic factors on the book's unit interval, together with
the exact first image and the strict, convergent right-sided tail of each nonfixed orbit. -/
theorem sharp_newton_error (α : ℝ) (hc : Real.cos α = α) :
    0 < α ∧ α < 1 ∧
    (∀ x ∈ Icc (0 : ℝ) 1, newton x - α = errorFactor α x * (x - α)^2) ∧
    ContinuousOn (errorFactor α) (Icc 0 1) ∧
    StrictAntiOn (errorFactor α) (Icc 0 1) ∧
    errorFactor α 0 = (1 - α) / α^2 ∧
    errorFactor α α = α / (2 * (1 + Real.sin α)) ∧
    errorFactor α 1 = (newton 1 - α) / (1 - α)^2 ∧
    0 < errorFactor α 1 ∧
    (∀ c : ℝ, (∀ x ∈ Icc (0 : ℝ) 1, c * (x - α)^2 ≤ newton x - α)
      ↔ c ≤ errorFactor α 1) ∧
    (∀ c : ℝ, (∀ x ∈ Icc (0 : ℝ) 1, newton x - α ≤ c * (x - α)^2)
      ↔ errorFactor α 0 ≤ c) ∧
    (∀ c : ℝ, (∀ x ∈ Icc α 1, newton x - α ≤ c * (x - α)^2)
      ↔ errorFactor α α ≤ c) ∧
    newton '' Icc 0 1 = Icc α 1 ∧
    newton 0 = 1 ∧ newton α = α ∧
    (∀ x ∈ Icc (0 : ℝ) 1, newton x = 1 ↔ x = 0) ∧
    (∀ x ∈ Icc (0 : ℝ) 1,
      Tendsto (fun n : ℕ => newton^[n] x) atTop (𝓝 α) ∧
      (x ≠ α →
        (∀ n : ℕ, α < newton^[n + 1] x ∧
          newton^[n + 2] x < newton^[n + 1] x) ∧
        Tendsto (fun n : ℕ => (newton^[n + 1] x - α) / (newton^[n] x - α)^2)
          atTop (𝓝 (errorFactor α α)))) := by
  obtain ⟨θ, hθ0, hθ1, hu, -⟩ := DottieIteration.cos_iterate_tendsto
  have hα := (hu α).mp hc
  have ha0 : 0 < α := hα ▸ hθ0
  have ha1 : α < 1 := hα ▸ hθ1
  have ha : α ∈ Icc (0 : ℝ) 1 := ⟨ha0.le, ha1.le⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have he (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) := exact_error hc hx
  have hm := factor_strictAnti ha
  have hct := factor_continuous α
  have hf := newton_root hc
  have hnonneg (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : α ≤ newton x := by
    rw [← sub_nonneg, he x hx]
    exact mul_nonneg (factor_pos ha hx).le (sq_nonneg _)
  have hpos (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hne : x ≠ α) : α < newton x := by
    rw [← sub_pos, he x hx]
    exact mul_pos (factor_pos ha hx) (sq_pos_of_ne_zero (sub_ne_zero.mpr hne))
  have hzero := he 0 h0
  rw [newton_zero, zero_sub, neg_sq] at hzero
  have hleft (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hx0 : 0 < x) (hxa : x ≤ α) :
      newton x < 1 := by
    have hs : (x - α)^2 < α^2 := by
      nlinarith [mul_pos hx0 (show 0 < 2 * α - x by linarith)]
    have hb := mul_lt_mul_of_pos_left hs (factor_pos ha h0)
    have hq := mul_le_mul_of_nonneg_right (hm.antitoneOn h0 hx hx.1) (sq_nonneg (x - α))
    linarith [he x hx]
  have hlt1 (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hx0 : x ≠ 0) : newton x < 1 := by
    rcases le_or_gt x α with h | h
    · exact hleft x hx (lt_of_le_of_ne hx.1 hx0.symm) h
    · exact (newton_right_lt ha hc hx h).trans_le hx.2
  have hmaps (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : newton x ∈ Icc α 1 := by
    refine ⟨hnonneg x hx, ?_⟩
    rcases eq_or_ne x 0 with rfl | hx0
    · rw [newton_zero]
    · exact (hlt1 x hx hx0).le
  have himage : newton '' Icc 0 1 = Icc α 1 := by
    apply Subset.antisymm
    · rintro y ⟨x, hx, rfl⟩
      exact hmaps x hx
    · have hh := intermediate_value_Icc' ha0.le
        (newton_continuous.mono (show Icc 0 α ⊆ Icc 0 1 from Icc_subset_Icc_right ha1.le))
      rw [hf, newton_zero] at hh
      exact hh.trans (image_mono (Icc_subset_Icc_right ha1.le))
  have hunit (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (n : ℕ) :
      newton^[n] x ∈ Icc 0 1 := by
    induction n with
    | zero => exact hx
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact Icc_subset_Icc_left ha0.le (hmaps _ ih)
  have hconv (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) :
      Tendsto (fun n : ℕ => newton^[n] x) atTop (𝓝 α) := by
    have hrate (n : ℕ) : |newton^[n] x - α| ≤ (1 / 2 : ℝ)^n * |x - α| := by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply', abs_of_nonneg (sub_nonneg.mpr (hnonneg _ (hunit x hx n))),
          he _ (hunit x hx n)]
        have hu := hunit x hx n
        have habs : |newton^[n] x - α| ≤ 1 := by
          rw [abs_le]
          constructor <;> linarith [hu.1, hu.2]
        calc
          _ ≤ (1 / 2) * (newton^[n] x - α)^2 :=
            mul_le_mul_of_nonneg_right (factor_le_half α hu) (sq_nonneg _)
          _ ≤ (1 / 2) * |newton^[n] x - α| := by
            rw [← sq_abs]
            have := mul_le_of_le_one_right (abs_nonneg (newton^[n] x - α)) habs
            nlinarith
          _ ≤ _ := by
            rw [pow_succ', mul_assoc]
            exact mul_le_mul_of_nonneg_left ih (by norm_num)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hpow := (tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_const |x - α|
    refine squeeze_zero (g := fun n => (1 / 2 : ℝ)^n * |x - α|)
      (fun _ => norm_nonneg _) (fun n => ?_) ?_
    · rw [Real.norm_eq_abs]
      exact hrate n
    · simpa only [zero_mul] using hpow
  have hratio (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) (hne : x ≠ α) :
      (∀ n : ℕ, α < newton^[n + 1] x ∧ newton^[n + 2] x < newton^[n + 1] x) ∧
      Tendsto (fun n : ℕ => (newton^[n + 1] x - α) / (newton^[n] x - α)^2)
        atTop (𝓝 (errorFactor α α)) := by
    have htail (n : ℕ) : α < newton^[n + 1] x := by
      induction n with
      | zero => simpa using hpos x hx hne
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        exact hpos _ (hunit x hx (n + 1)) ih.ne'
    refine ⟨fun n => ⟨htail n, ?_⟩, ?_⟩
    · rw [show n + 2 = (n + 1) + 1 by omega, Function.iterate_succ_apply']
      exact newton_right_lt ha hc (hunit x hx (n + 1)) (htail n)
    have hwithin := tendsto_nhdsWithin_iff.mpr
      ⟨hconv x hx, Eventually.of_forall (hunit x hx)⟩
    apply ((hct α ha).tendsto.comp hwithin).congr
    intro n
    have hn : newton^[n] x ≠ α := by
      cases n with
      | zero => exact hne
      | succ n => exact (htail n).ne'
    rw [Function.comp_apply, Function.iterate_succ_apply', he _ (hunit x hx n),
      mul_div_cancel_right₀ _ (pow_ne_zero _ (sub_ne_zero.mpr hn))]
  refine ⟨ha0, ha1, he, hct, hm, ?_, factor_at_root hc, ?_, factor_pos ha h1,
    ?_, ?_, ?_, himage, newton_zero, hf, ?_, fun x hx => ⟨hconv x hx, hratio x hx⟩⟩
  · exact (eq_div_iff (pow_ne_zero _ ha0.ne')).mpr hzero.symm
  · exact (eq_div_iff (pow_ne_zero _ (sub_ne_zero.mpr ha1.ne'))).mpr (he 1 h1).symm
  · intro c
    constructor
    · intro h
      have hh := h 1 h1
      rw [he 1 h1] at hh
      exact le_of_mul_le_mul_right hh (sq_pos_of_ne_zero (sub_ne_zero.mpr ha1.ne'))
    · intro h x hx
      rw [he x hx]
      exact mul_le_mul_of_nonneg_right (h.trans (hm.antitoneOn hx h1 hx.2)) (sq_nonneg _)
  · intro c
    constructor
    · intro h
      have hh := h 0 h0
      rw [he 0 h0] at hh
      exact le_of_mul_le_mul_right hh (sq_pos_of_ne_zero (sub_ne_zero.mpr ha0.ne))
    · intro h x hx
      rw [he x hx]
      exact mul_le_mul_of_nonneg_right ((hm.antitoneOn h0 hx hx.1).trans h) (sq_nonneg _)
  · intro c
    constructor
    · intro h
      have hlim := (hratio 1 h1 ha1.ne').2
      apply le_of_tendsto hlim
      filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
      obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
      have hmember : newton^[m + 1] 1 ∈ Icc α 1 :=
        ⟨((hratio 1 h1 ha1.ne').1 m).1.le, (hunit 1 h1 _).2⟩
      rw [Function.iterate_succ_apply']
      exact (div_le_iff₀ (sq_pos_of_ne_zero
        (sub_ne_zero.mpr ((hratio 1 h1 ha1.ne').1 m).1.ne'))).mpr (h _ hmember)
    · intro h x hx
      have hx' : x ∈ Icc (0 : ℝ) 1 := Icc_subset_Icc_left ha0.le hx
      rw [he x hx']
      exact mul_le_mul_of_nonneg_right ((hm.antitoneOn ha hx' hx.1).trans h) (sq_nonneg _)
  · intro x hx
    exact ⟨fun h => by by_contra hn; linarith [hlt1 x hx hn], fun h => h ▸ newton_zero⟩

end D5.S3.Analytic.PowerSeries.DottieNewton
