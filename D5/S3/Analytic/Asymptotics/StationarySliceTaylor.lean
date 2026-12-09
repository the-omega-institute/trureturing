/- GID: D5/S3/Analytic/Asymptotics/StationarySliceTaylor
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/StationarySliceTaylor
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Taylor]
   utility: none
   digest: Uniform quadratic remainder along a family of stationary slices. -/

module

public import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The baseline value expansion sets the curvature for all approaching stationary slices. -/

public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.Asymptotics.StationarySliceTaylor

open _root_.Asymptotics Filter Set
open scoped Asymptotics ContDiff Topology

private theorem stationaryTaylor {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hf : ContDiffOn ℝ 2 f (uIcc a b)) (hstat : HasDerivAt f 0 a) :
    ∃ c ∈ Ioo a b, f b - f a = iteratedDeriv 2 f c * (b - a) ^ 2 / 2 := by
  obtain ⟨c, hc, he⟩ := taylor_mean_remainder_lagrange_iteratedDeriv (n := 1) hab.ne hf
  have hu := uniqueDiffOn_uIcc hab.ne
  have ha : a ∈ uIcc a b := left_mem_uIcc
  have hz := hstat.hasDerivWithinAt.derivWithin (hu a ha)
  have ht : taylorWithinEval f 1 (uIcc a b) a b = f a := by
    rw [taylorWithinEval_succ f 0, taylor_within_zero_eval, iteratedDerivWithin_one, hz]
    simp
  rw [ht] at he
  exact ⟨c, by simpa [uIoo_of_le hab.le] using hc, by simpa using he⟩

private theorem stationaryUniformEstimate {F : ℝ → ℝ → ℝ} {a b : ℝ → ℝ} {K : ℝ}
    (ha : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hb : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hG : Tendsto (fun p : ℝ × ℝ => iteratedDeriv 2 (F p.1) p.2) (𝓝 (0, 0)) (𝓝 K))
    (hinterval : ∀ᶠ δ in 𝓝[>] (0 : ℝ), a δ ≤ b δ ∧
      ContDiffOn ℝ 2 (F δ) (uIcc (a δ) (b δ)) ∧ HasDerivAt (F δ) 0 (a δ)) :
    (fun δ => F δ (b δ) - F δ (a δ) - K / 2 * (b δ - a δ) ^ 2)
      =o[𝓝[>] (0 : ℝ)] (fun δ => (b δ - a δ) ^ 2) := by
  refine isLittleO_iff.2 (fun e he => ?_)
  have hnear : {p : ℝ × ℝ | dist (iteratedDeriv 2 (F p.1) p.2) K < 2 * e} ∈ 𝓝 (0, 0) :=
    hG.eventually (Metric.ball_mem_nhds K (by positivity))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hnear
  have hd : ∀ᶠ δ in 𝓝[>] (0 : ℝ), dist δ 0 < ε :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Metric.ball_mem_nhds 0 hε)
  have haε := ha.eventually (Metric.ball_mem_nhds 0 hε)
  have hbε := hb.eventually (Metric.ball_mem_nhds 0 hε)
  filter_upwards [hinterval, hd, haε, hbε] with δ hδ hd haε hbε
  rcases eq_or_lt_of_le hδ.1 with hab | hab
  · simp [hab]
  obtain ⟨c, hc, hEq⟩ := stationaryTaylor hab hδ.2.1 hδ.2.2
  have hcε : dist c (0 : ℝ) < ε := by
    rw [Real.dist_eq, sub_zero, abs_lt] at haε hbε ⊢
    exact ⟨haε.1.trans hc.1, hc.2.trans hbε.2⟩
  have hmem : (δ, c) ∈ Metric.ball ((0, 0) : ℝ × ℝ) ε := by
    change dist (δ, c) ((0, 0) : ℝ × ℝ) < ε
    rw [Prod.dist_eq]
    exact max_lt hd hcε
  have hsmall := hball hmem
  change dist (iteratedDeriv 2 (F δ) c) K < 2 * e at hsmall
  rw [hEq, show iteratedDeriv 2 (F δ) c * (b δ - a δ) ^ 2 / 2 -
      K / 2 * (b δ - a δ) ^ 2 = ((iteratedDeriv 2 (F δ) c - K) / 2) * (b δ - a δ) ^ 2 by ring,
    norm_mul]
  have hle : ‖(iteratedDeriv 2 (F δ) c - K) / 2‖ ≤ e := by
    rw [norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show (0 : ℝ) < 2 by norm_num), div_le_iff₀ (by norm_num)]
    rw [Real.dist_eq, mul_comm] at hsmall
    exact hsmall.le
  exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)

private theorem continuousSliceSecondDerivative {F : ℝ × ℝ → ℝ} {p₀ : ℝ × ℝ}
    (hF : ContDiffAt ℝ 2 F p₀) :
    ContinuousAt (fun p : ℝ × ℝ => iteratedDeriv 2 (fun y => F (p.1, y)) p.2) p₀ := by
  let v : ℝ × ℝ := (0, 1)
  let J : ℝ × ℝ → ℝ := fun p => fderiv ℝ F p v
  let H : ℝ × ℝ → ℝ := fun p => fderiv ℝ J p v
  have hJ : ContDiffAt ℝ 1 J p₀ :=
    (hF.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
  have hH : ContinuousAt H p₀ :=
    (hJ.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hJloc := hJ.eventually (by simp)
  have hFloc := hF.eventually (by simp)
  apply hH.congr_of_eventuallyEq
  filter_upwards [hJloc, hFloc.eventually_nhds] with p hJp hFp
  have hv : ContinuousAt (fun y : ℝ => (p.1, y)) p.2 := by fun_prop
  have hlocal : (fun y => deriv (fun z => F (p.1, z)) y) =ᶠ[𝓝 p.2] fun y => J (p.1, y) := by
    filter_upwards [hv.tendsto hFp] with y hFy
    change ContDiffAt ℝ 2 F (p.1, y) at hFy
    exact (((hFy.differentiableAt (by norm_num)).hasFDerivAt.comp y
      (hasFDerivAt_prodMk_right p.1 y)).hasDerivAt).deriv
  rw [show (2 : ℕ) = 1 + 1 by decide, iteratedDeriv_succ, iteratedDeriv_one, hlocal.deriv_eq]
  exact (((hJp.differentiableAt (by norm_num)).hasFDerivAt.comp p.2
    (hasFDerivAt_prodMk_right p.1 p.2)).hasDerivAt).deriv

private theorem eventuallySmoothSliceIntervals {F : ℝ × ℝ → ℝ} {a b : ℝ → ℝ}
    (hF : ContDiffAt ℝ 2 F (0, 0))
    (ha : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hb : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hab : ∀ᶠ δ in 𝓝[>] (0 : ℝ), a δ ≤ b δ) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ContDiffOn ℝ 2 (fun y => F (δ, y)) (uIcc (a δ) (b δ)) := by
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp (hF.eventually (by simp))
  have hd : ∀ᶠ δ in 𝓝[>] (0 : ℝ), dist δ 0 < ε :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Metric.ball_mem_nhds 0 hε)
  have haε := ha.eventually (Metric.ball_mem_nhds 0 hε)
  have hbε := hb.eventually (Metric.ball_mem_nhds 0 hε)
  filter_upwards [hab, hd, haε, hbε] with δ hab hd haε hbε
  intro y hy
  rw [uIcc_of_le hab] at hy
  have hyε : dist y (0 : ℝ) < ε := by
    rw [Real.dist_eq, sub_zero, abs_lt] at haε hbε ⊢
    exact ⟨haε.1.trans_le hy.1, hy.2.trans_lt hbε.2⟩
  have hmem : (δ, y) ∈ Metric.ball ((0, 0) : ℝ × ℝ) ε := by
    change dist (δ, y) ((0, 0) : ℝ × ℝ) < ε
    rw [Prod.dist_eq]
    exact max_lt hd hyε
  have hFy : ContDiffAt ℝ 2 F (δ, y) := hball hmem
  exact (hFy.comp y (by fun_prop)).contDiffWithinAt

private theorem baselineCurvature {F : ℝ × ℝ → ℝ} {U : ℝ}
    (hF : ContDiffAt ℝ 2 F (0, 0))
    (hval : (fun q => F (0, q) - F (0, 0) - U * q ^ 2) =o[𝓝[>] (0 : ℝ)]
      (fun q => q ^ 2)) :
    iteratedDeriv 2 (fun q => F (0, q)) 0 = 2 * U := by
  let f : ℝ → ℝ := fun q => F (0, q)
  let l := 𝓝[>] (0 : ℝ)
  let u (q : ℝ) := f q - f 0 - U * q ^ 2
  have hqu : Tendsto (fun q => u q / q ^ 2) l (𝓝 0) := hval.tendsto_div_nhds_zero
  have hq : Tendsto (fun q : ℝ => q) l (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hnonzero : ∀ᶠ q in l, q ≠ 0 := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with q hq
    exact (show 0 < q from hq).ne'
  have hratio : Tendsto (fun q => (f q - f 0) / q ^ 2) l (𝓝 U) := by
    have h := hqu.add (tendsto_const_nhds (x := U))
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [hnonzero] with q hq
    dsimp [u]
    field_simp
    ring
  have hfirst : Tendsto (fun q => (f q - f 0) / q) l (𝓝 0) := by
    have h := hratio.mul hq
    rw [mul_zero] at h
    apply h.congr'
    filter_upwards [hnonzero] with q hq
    field_simp
  have hdiff : DifferentiableAt ℝ f 0 :=
    (hF.comp 0 (show ContDiffAt ℝ 2 (fun q : ℝ => (0, q)) 0 by fun_prop)).differentiableAt
      (by norm_num)
  have hslope := (hasDerivWithinAt_iff_tendsto_slope' (s := Ioi (0 : ℝ)) (by simp)).1
    hdiff.hasDerivAt.hasDerivWithinAt
  have hfirstSlope : Tendsto (slope f 0) l (𝓝 0) := by
    apply hfirst.congr'
    filter_upwards with q
    rw [slope_def_field, sub_zero]
  have hzero := tendsto_nhds_unique hslope hfirstSlope
  have hstat : HasDerivAt f 0 0 := by
    have hf := hdiff.hasDerivAt
    rw [hzero] at hf
    exact hf
  let F₀ : ℝ × ℝ → ℝ := fun p => f p.2
  have hF₀ : ContDiffAt ℝ 2 F₀ (0, 0) :=
    hF.comp (0, 0) (show ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (0, p.2)) (0, 0) by fun_prop)
  have hG := (continuousSliceSecondDerivative hF₀).tendsto
  let L := iteratedDeriv 2 f 0
  have hG' : Tendsto (fun p : ℝ × ℝ => iteratedDeriv 2 f p.2)
      (𝓝 (0, 0)) (𝓝 L) := hG
  have hab : ∀ᶠ q in l, (0 : ℝ) ≤ q := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with q hq
    exact (show 0 < q from hq).le
  have hi := eventuallySmoothSliceIntervals hF₀ tendsto_const_nhds hq hab
  have hi' : ∀ᶠ q in l, (0 : ℝ) ≤ q ∧ ContDiffOn ℝ 2 f (uIcc 0 q) ∧ HasDerivAt f 0 0 := by
    filter_upwards [hab, hi] with q hqab hqf
    exact ⟨hqab, hqf, hstat⟩
  have herr := stationaryUniformEstimate (F := fun _ => f) (K := L)
    tendsto_const_nhds hq hG' hi'
  have hh : (fun q => f q - f 0 - L / 2 * q ^ 2) =o[l] (fun q => q ^ 2) := by
    simpa only [sub_zero] using herr
  have hratioL : Tendsto (fun q => (f q - f 0) / q ^ 2) l (𝓝 (L / 2)) := by
    have h := hh.tendsto_div_nhds_zero.add (tendsto_const_nhds (x := L / 2))
    rw [zero_add] at h
    apply h.congr'
    filter_upwards [hnonzero] with q hq
    field_simp
    ring
  have hLu := tendsto_nhds_unique hratioL hratio
  change L = 2 * U
  linarith

/-- A stationary slice changes by its baseline quadratic coefficient times the squared
displacement, with a remainder uniform along the approaching slices. -/
theorem stationary_slice_remainder {F : ℝ × ℝ → ℝ} {a b : ℝ → ℝ} {U : ℝ}
    (hF : ContDiffAt ℝ 2 F (0, 0))
    (hbaseline : (fun q => F (0, q) - F (0, 0) - U * q ^ 2) =o[𝓝[>] (0 : ℝ)]
      (fun q => q ^ 2))
    (ha : Tendsto a (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hb : Tendsto b (𝓝[>] (0 : ℝ)) (𝓝 0))
    (hab : ∀ᶠ δ in 𝓝[>] (0 : ℝ), a δ ≤ b δ)
    (hstationary : ∀ᶠ δ in 𝓝[>] (0 : ℝ), HasDerivAt (fun y => F (δ, y)) 0 (a δ)) :
    (fun δ => F (δ, b δ) - F (δ, a δ) - U * (b δ - a δ) ^ 2)
      =o[𝓝[>] (0 : ℝ)] (fun δ => (b δ - a δ) ^ 2) := by
  have hcurv := baselineCurvature hF hbaseline
  have hG : Tendsto (fun p : ℝ × ℝ => iteratedDeriv 2 (fun y => F (p.1, y)) p.2)
      (𝓝 (0, 0)) (𝓝 (2 * U)) := by
    simpa only [hcurv] using (continuousSliceSecondDerivative hF).tendsto
  have hslices := eventuallySmoothSliceIntervals hF ha hb hab
  have hinterval : ∀ᶠ δ in 𝓝[>] (0 : ℝ), a δ ≤ b δ ∧
      ContDiffOn ℝ 2 (fun y => F (δ, y)) (uIcc (a δ) (b δ)) ∧
      HasDerivAt (fun y => F (δ, y)) 0 (a δ) := by
    filter_upwards [hab, hslices, hstationary] with δ hle hsmooth hstat
    exact ⟨hle, hsmooth, hstat⟩
  have hTaylor := stationaryUniformEstimate (F := fun δ y => F (δ, y)) (a := a) (b := b)
    (K := 2 * U) ha hb hG hinterval
  rwa [show 2 * U / 2 = U by ring] at hTaylor

end D5.S3.Analytic.Asymptotics.StationarySliceTaylor
