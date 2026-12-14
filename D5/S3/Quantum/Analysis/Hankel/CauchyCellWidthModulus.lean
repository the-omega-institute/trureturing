/- GID: D5/S3/Quantum/Analysis/Hankel/CauchyCellWidthModulus
   generality: I
   mirror-B: none(waiver:evidence-not-specified-by-formal-manifest)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive compact secant and derivative bounds for the equal-cell Cauchy profile. -/

import D5.S3.Quantum.Analysis.Hankel.CauchyCellWidthStrict
import Mathlib.MeasureTheory.Function.AbsolutelyContinuous
import Mathlib.Analysis.Calculus.Deriv.Slope

open Filter Function MeasureTheory Real Set TraceClass
open D5.S3.Quantum.Analysis.Hankel
open scoped ENNReal Topology

namespace D5.S3.Quantum.Analysis.Hankel.CauchyCell
noncomputable section

local notation "ν" => (@AddCircle.haarAddCircle phasePeriod positivePhasePeriod)

private def averagedPhaseProfile (a b : ℝ) : ℝ :=
  ∫ θ, ‖∫ t, modulatedPhaseSample a (t, θ) ∂exponentialMeasure b‖ ∂ν

def phaseTriangleGap (a b : ℝ) : ℝ := profile a - averagedPhaseProfile a b

theorem phaseTriangleGap_pos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    0 < phaseTriangleGap a b :=
  sub_pos.mpr (mean_incoming_lt_profile ha hb)

private theorem abs_averages_sub_le {T Θ E : Type*}
    [MeasurableSpace T] [MeasurableSpace Θ] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure T} [SFinite μ] {η : Measure Θ} [SFinite η]
    {F G : T × Θ → E} (hF : Integrable F (μ.prod η)) (hG : Integrable G (μ.prod η)) :
    |(∫ θ, ‖∫ t, F (t, θ) ∂μ‖ ∂η) - (∫ θ, ‖∫ t, G (t, θ) ∂μ‖ ∂η)| ≤
      ∫ t, ∫ θ, ‖F (t, θ) - G (t, θ)‖ ∂η ∂μ := by
  have hFG := hF.sub hG
  have hFi := hF.integral_prod_right.norm
  have hGi := hG.integral_prod_right.norm
  rw [← integral_sub hFi hGi, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_integral_swap (f := fun t θ => ‖F (t, θ) - G (t, θ)‖) (by exact hFG.norm)]
  apply integral_mono_ae (hFi.sub hGi).norm hFG.integral_norm_prod_right
  filter_upwards [hF.prod_left_ae, hG.prod_left_ae] with θ hθF hθG
  change ‖‖∫ t, F (t, θ) ∂μ‖ - ‖∫ t, G (t, θ) ∂μ‖‖ ≤
    ∫ t, ‖F (t, θ) - G (t, θ)‖ ∂μ
  rw [Real.norm_eq_abs]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← integral_sub hθF hθG]
  exact norm_integral_le_integral_norm _

private def phaseShift (t : ℝ) : PhaseCircle ≃ᵐ PhaseCircle :=
  MeasurableEquiv.addRight (-(t : PhaseCircle))

private theorem phaseShift_preserves (t : ℝ) : MeasurePreserving (phaseShift t) ν ν :=
  measurePreserving_add_right ν (-(t : PhaseCircle))

theorem averagedProfile_width_dist {a b c : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    |averagedPhaseProfile b c - averagedPhaseProfile a c| ≤
      ∫ θ, ‖equalCellCircleField b θ - equalCellCircleField a θ‖ ∂ν := by
  let _ : IsProbabilityMeasure (exponentialMeasure c) := exponentialMeasure_probability hc
  unfold averagedPhaseProfile
  refine (abs_averages_sub_le (modulatedPhaseSample_integrable hb (exponentialMeasure c))
    (modulatedPhaseSample_integrable ha (exponentialMeasure c))).trans_eq ?_
  have h (t : ℝ) : (∫ θ, ‖modulatedPhaseSample b (t, θ) - modulatedPhaseSample a (t, θ)‖ ∂ν) =
      ∫ θ, ‖equalCellCircleField b θ - equalCellCircleField a θ‖ ∂ν := by
    calc
      _ = ∫ θ, ‖equalCellCircleField b (phaseShift t θ) -
          equalCellCircleField a (phaseShift t θ)‖ ∂ν := by
        apply integral_congr_ae
        apply ae_of_all
        intro θ
        change ‖modulation t (equalCellCircleField b (phaseShift t θ)) -
          modulation t (equalCellCircleField a (phaseShift t θ))‖ = _
        rw [← map_sub]
        exact modulation_norm _ _
      _ = _ := (phaseShift_preserves t).integral_comp'
        (fun θ => ‖equalCellCircleField b θ - equalCellCircleField a θ‖)
  simp only [h, integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul]

private theorem weighted_incoming_integrable {b c : ℝ} (hb : 0 < b) (hc : 0 < c) :
    Integrable (fun z : ℝ × PhaseCircle => density c z.1 • modulatedPhaseSample b z)
      ((volume : Measure ℝ).prod ν) := by
  let ρ (p : ℝ × PhaseCircle) := ENNReal.ofReal (density c p.1)
  have hρ : Measurable ρ := (density_measurable c).ennreal_ofReal.comp measurable_fst
  let _ : IsProbabilityMeasure (exponentialMeasure c) := exponentialMeasure_probability hc
  have hi := modulatedPhaseSample_integrable hb (exponentialMeasure c)
  have hprod : (exponentialMeasure c).prod ν = (volume.prod ν).withDensity ρ := by
    unfold exponentialMeasure
    rw [prod_withDensity_left (density_measurable c).ennreal_ofReal]
  rw [hprod] at hi
  have h := (integrable_withDensity_iff_integrable_smul' hρ
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)).mp hi
  simpa only [ρ, ENNReal.toReal_ofReal (density_nonneg hc _)] using h

theorem averagedProfile_time_dist {b c d : ℝ} (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    |averagedPhaseProfile b d - averagedPhaseProfile b c| ≤
      (∫ t : ℝ, |density d t - density c t|) * profile b := by
  unfold averagedPhaseProfile
  simp only [integral_exponentialMeasure_eq hc, integral_exponentialMeasure_eq hd]
  refine (abs_averages_sub_le (weighted_incoming_integrable hb hd)
    (weighted_incoming_integrable hb hc)).trans_eq ?_
  have hpoint (t : ℝ) (θ : PhaseCircle) :
      ‖density d t • modulatedPhaseSample b (t, θ) -
        density c t • modulatedPhaseSample b (t, θ)‖ =
      |density d t - density c t| * ‖equalCellCircleField b (phaseShift t θ)‖ := by
    rw [← sub_smul, norm_smul, Real.norm_eq_abs]
    exact congrArg (_ * ·) (modulation_norm _ _)
  simp only [hpoint, integral_const_mul]
  rw [show (fun t : ℝ => |density d t - density c t| *
      (∫ θ, ‖equalCellCircleField b (phaseShift t θ)‖ ∂ν)) =
      (fun t => |density d t - density c t| * profile b) by
    funext t
    rw [(phaseShift_preserves t).integral_comp' (fun θ => ‖equalCellCircleField b θ‖)]
    rfl]
  rw [integral_mul_const]


private theorem circleField_logDist_all {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    (∫ θ, ‖equalCellCircleField b θ - equalCellCircleField a θ‖ ∂ν) ≤
      4 * exp (-1) * |log b - log a| := by
  rcases le_total a b with hab | hba
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.strictMonoOn_log.monotoneOn ha hb hab)),
      ← log_div hb.ne' ha.ne']
    exact (circleField_density_dist_le ha hb).trans
      (by nlinarith only [density_L1_scale_bound ha hab])
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (Real.strictMonoOn_log.monotoneOn hb ha hba)),
      ← log_div ha.ne' hb.ne']
    have h := (circleField_density_dist_le hb ha).trans
      (show 2 * (∫ t : ℝ, |density a t - density b t|) ≤ 4 * exp (-1) * log (a / b) by
        nlinarith only [density_L1_scale_bound hb hba])
    simpa only [norm_sub_rev] using h

private theorem timeDensity_logDist_all {c d : ℝ} (hc : 0 < c) (hd : 0 < d) :
    (∫ t : ℝ, |density d t - density c t|) ≤ 2 * exp (-1) * |log d - log c| := by
  rcases le_total c d with hcd | hdc
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.strictMonoOn_log.monotoneOn hc hd hcd)),
      ← log_div hd.ne' hc.ne']
    exact density_L1_scale_bound hc hcd
  · rw [abs_sub_comm (log d) (log c),
      abs_of_nonneg (sub_nonneg.mpr (Real.strictMonoOn_log.monotoneOn hd hc hdc)),
      ← log_div hc.ne' hd.ne']
    simpa only [abs_sub_comm (density c _) (density d _)] using density_L1_scale_bound hd hdc

private theorem profile_le_fieldDist {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    |profile b - profile a| ≤ ∫ θ, ‖equalCellCircleField b θ - equalCellCircleField a θ‖ ∂ν := by
  have hiA := (equalCellCircleField_integrable ha).norm
  have hiB := (equalCellCircleField_integrable hb).norm
  unfold profile
  rw [← integral_sub hiB hiA, ← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm _).trans ?_
  apply integral_mono (hiB.sub hiA).norm
    ((equalCellCircleField_integrable hb).sub (equalCellCircleField_integrable ha)).norm
  intro θ
  change ‖‖equalCellCircleField b θ‖ - ‖equalCellCircleField a θ‖‖ ≤
    ‖equalCellCircleField b θ - equalCellCircleField a θ‖
  rw [Real.norm_eq_abs]
  exact abs_norm_sub_norm_le _ _

theorem phaseGap_logDist {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    |phaseTriangleGap b d - phaseTriangleGap a c| ≤
      8 * exp (-1) * |log b - log a| +
        (2 * exp (-1) * |log d - log c|) * profile a := by
  have hq := (profile_le_fieldDist ha hb).trans (circleField_logDist_all ha hb)
  have hwidth := (averagedProfile_width_dist ha hb hd).trans (circleField_logDist_all ha hb)
  have hnon : 0 ≤ profile a := integral_nonneg fun _ => norm_nonneg _
  have htime := (averagedProfile_time_dist ha hc hd).trans
    (mul_le_mul_of_nonneg_right (timeDensity_logDist_all hc hd) hnon)
  have hA := (abs_sub_le (averagedPhaseProfile b d) (averagedPhaseProfile a d)
    (averagedPhaseProfile a c)).trans (add_le_add hwidth htime)
  have hdiff : phaseTriangleGap b d - phaseTriangleGap a c =
      (profile b - profile a) - (averagedPhaseProfile b d - averagedPhaseProfile a c) := by
    unfold phaseTriangleGap
    ring
  rw [hdiff]
  calc
    _ ≤ |profile b - profile a| +
        |averagedPhaseProfile b d - averagedPhaseProfile a c| := abs_sub _ _
    _ ≤ _ := by linarith only [hq, hA]

theorem phaseGap_joint_continuous :
    ContinuousOn (fun p : ℝ × ℝ => phaseTriangleGap p.1 p.2) (Ioi 0 ×ˢ Ioi 0) := by
  intro p hp
  have ha : 0 < p.1 := hp.1
  have hc : 0 < p.2 := hp.2
  let K (q : ℝ × ℝ) := 8 * exp (-1) * |log q.1 - log p.1| +
    (2 * exp (-1) * |log q.2 - log p.2|) * profile p.1
  have hK : ContinuousAt K p := by
    have h₁ := (continuousAt_log ha.ne').comp continuousAt_fst
    have h₂ := (continuousAt_log hc.ne').comp continuousAt_snd
    exact (continuousAt_const.mul (h₁.sub continuousAt_const).abs).add
      ((continuousAt_const.mul (h₂.sub continuousAt_const).abs).mul continuousAt_const)
  have h0 : K p = 0 := by simp [K]
  have hKt : Tendsto K (𝓝[Ioi (0 : ℝ) ×ˢ Ioi (0 : ℝ)] p) (𝓝 0) :=
    h0 ▸ hK.continuousWithinAt
  apply tendsto_iff_dist_tendsto_zero.2
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hKt
  filter_upwards [self_mem_nhdsWithin] with q hq
  rw [Real.dist_eq]
  exact phaseGap_logDist ha hq.1 hc hq.2



/-- The scale mixture controls the drop by the strict phase loss and by the logarithmic modulus. -/
theorem profile_drop_bounds {a b : ℝ} (ha : 0 < a) (hab : a < b) :
    0 < (b - a) / b * phaseTriangleGap a b ∧
    (b - a) / b * phaseTriangleGap a b ≤ profile a - profile b ∧
    profile a - profile b ≤ 4 * exp (-1) * log (b / a) := by
  have hb := ha.trans hab
  let μ := exponentialMeasure b
  let _ : IsProbabilityMeasure μ := exponentialMeasure_probability hb
  let α := a/b
  let β := 1 - α
  have hα : 0 ≤ α := div_nonneg ha.le hb.le
  have hβ : 0 < β := sub_pos.mpr ((div_lt_iff₀ hb).mpr (by simpa using hab))
  have hbWeight : β = (b-a)/b := by dsimp [β,α]; rw [sub_div, div_self hb.ne']
  let F (θ : PhaseCircle) := equalCellCircleField a θ
  let G (θ : PhaseCircle) := ∫ t, modulatedPhaseSample a (t, θ) ∂μ
  have hF : Integrable F ν := equalCellCircleField_integrable ha
  have hG : Integrable G ν := (modulatedPhaseSample_integrable ha μ).integral_prod_right
  have hnorm (θ : PhaseCircle) : ‖equalCellCircleField b θ‖ ≤ α * ‖F θ‖ + β * ‖G θ‖ := by
    rw [equalCellCircleField_scale_mixture ha (ha.trans hab) θ]
    have h := norm_add_le (α • F θ) (β • G θ)
    simpa only [norm_smul, Real.norm_of_nonneg hα, Real.norm_of_nonneg hβ.le] using h
  have hq : profile b ≤ α * profile a + β * averagedPhaseProfile a b := by
    unfold profile averagedPhaseProfile
    calc
      _ ≤ ∫ θ, α * ‖F θ‖ + β * ‖G θ‖ ∂ν :=
        integral_mono (equalCellCircleField_integrable hb).norm
          ((hF.norm.const_mul α).add (hG.norm.const_mul β)) hnorm
      _ = _ := by
        rw [integral_add (hF.norm.const_mul α) (hG.norm.const_mul β),
          integral_const_mul, integral_const_mul]
  rw [← hbWeight]
  refine ⟨mul_pos hβ (phaseTriangleGap_pos ha hb), ?_, ?_⟩
  · unfold phaseTriangleGap
    rw [mul_sub]
    have hweights : α + β = 1 := by dsimp [β]; ring
    nlinarith only [hq, congrArg (fun t : ℝ => t * profile a) hweights]
  · exact (le_abs_self _).trans (by rw [abs_sub_comm]; exact profile_log_dist_le ha hab.le)

theorem phaseGap_compact_min {a B : ℝ} (ha : 0 < a) (hB : a ≤ B) :
    ∃ q ∈ Icc a B ×ˢ Icc a B, IsMinOn (fun p : ℝ × ℝ => phaseTriangleGap p.1 p.2)
      (Icc a B ×ˢ Icc a B) q ∧ 0 < phaseTriangleGap q.1 q.2 := by
  have haB : Icc a B ⊆ Ioi 0 := fun _ h => ha.trans_le h.1
  obtain ⟨q, hq, hmin⟩ := (isCompact_Icc.prod isCompact_Icc).exists_isMinOn
    ((nonempty_Icc.mpr hB).prod (nonempty_Icc.mpr hB))
    (phaseGap_joint_continuous.mono (prod_mono haB haB))
  exact ⟨q, hq, hmin, phaseTriangleGap_pos (haB hq.1) (haB hq.2)⟩

theorem profile_linear_bounds {a B m x y : ℝ} (ha : 0 < a)
    (hx : x ∈ Icc a B) (hy : y ∈ Icc a B) (hxy : x < y) (hm : 0 < m)
    (hmin : ∀ p ∈ Icc a B ×ˢ Icc a B, m ≤ phaseTriangleGap p.1 p.2) :
    m / B * (y - x) ≤ profile x - profile y ∧
      profile x - profile y ≤ (4 * exp (-1) / a) * (y - x) := by
  have hx' := ha.trans_le hx.1
  have hy' := hx'.trans hxy
  have hB' := hy'.trans_le hy.2
  have hpos := sub_pos.mpr hxy
  obtain ⟨_, hlow, hupp⟩ := profile_drop_bounds hx' hxy
  constructor
  · refine le_trans ?_ hlow
    have hm' : m ≤ phaseTriangleGap x y := hmin (x, y) ⟨hx, hy⟩
    calc
      m / B * (y - x) = (y - x) * m / B := by ring
      _ ≤ (y - x) * m / y :=
        div_le_div_of_nonneg_left (mul_nonneg hpos.le hm.le) hy' hy.2
      _ ≤ (y - x) * phaseTriangleGap x y / y :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hm' hpos.le) hy'.le
      _ = (y - x) / y * phaseTriangleGap x y := by ring
  · refine hupp.trans ?_
    have hlog := log_le_sub_one_of_pos (div_pos hy' hx')
    rw [← div_self hx'.ne', ← sub_div] at hlog
    have hratio : log (y / x) ≤ (y - x) / a :=
      hlog.trans (div_le_div_of_nonneg_left hpos.le ha hx.1)
    have h := mul_le_mul_of_nonneg_left hratio (show 0 ≤ 4 * exp (-1) by positivity)
    convert h using 1
    ring

theorem profile_compact_lipschitz {a B : ℝ} (ha : 0 < a) (hB : a ≤ B) :
    LipschitzOnWith ⟨4 * exp (-1) / a, by positivity⟩ profile (Icc a B) := by
  obtain ⟨q, hq, hmin, hpos⟩ := phaseGap_compact_min ha hB
  let m := phaseTriangleGap q.1 q.2
  have hmin' (p : ℝ × ℝ) (hp : p ∈ Icc a B ×ˢ Icc a B) : m ≤ phaseTriangleGap p.1 p.2 :=
    hmin hp
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hdir (v w : ℝ) (hv : v ∈ Icc a B) (hw : w ∈ Icc a B) (hvw : v < w) :
      dist (profile v) (profile w) ≤ (4 * exp (-1) / a) * dist v w := by
    rw [Real.dist_eq, Real.dist_eq, abs_sub_comm v w, abs_of_nonneg (sub_nonneg.mpr hvw.le)]
    rw [abs_of_nonneg (sub_nonneg.mpr (profile_strictAntiOn (ha.trans_le hv.1)
      (ha.trans_le hw.1) hvw).le)]
    exact (profile_linear_bounds ha hv hw hvw hpos hmin').2
  change dist (profile x) (profile y) ≤ (4 * exp (-1) / a) * dist x y
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hdir x y hx hy hxy
  · simp
  · rw [dist_comm, dist_comm x y]
    exact hdir y x hy hx hyx

theorem profile_absolutelyContinuous {a B : ℝ} (ha : 0 < a) (hB : a ≤ B) :
    AbsolutelyContinuousOnInterval profile a B := by
  apply LipschitzOnWith.absolutelyContinuousOnInterval (K := ⟨4 * exp (-1) / a, by positivity⟩)
  rw [uIcc_of_le hB]
  exact profile_compact_lipschitz ha hB


private theorem profile_derivative_bounds_at {a B m x : ℝ} (ha : 0 < a)
    (hx : x ∈ Ioo a B) (hm : 0 < m)
    (hmin : ∀ p ∈ Icc a B ×ˢ Icc a B, m ≤ phaseTriangleGap p.1 p.2)
    (hd : DifferentiableAt ℝ profile x) :
    m / B ≤ -deriv profile x ∧ -deriv profile x ≤ 4 * exp (-1) / a := by
  let D (t : ℝ) := (profile x - profile (x + t)) / t
  have hD : Tendsto D (𝓝[>] (0 : ℝ)) (𝓝 (-deriv profile x)) := by
    convert hd.hasDerivAt.tendsto_slope_zero_right.neg using 1
    funext t
    simp only [D, smul_eq_mul, div_eq_mul_inv]
    ring
  have htB : ∀ᶠ t : ℝ in 𝓝[>] 0, t < B - x :=
    (gt_mem_nhds (sub_pos.mpr hx.2)).filter_mono nhdsWithin_le_nhds
  have hDb : ∀ᶠ t in 𝓝[>] (0 : ℝ), m / B ≤ D t ∧ D t ≤ 4 * exp (-1) / a := by
    filter_upwards [self_mem_nhdsWithin, htB] with t ht ht'
    have htpos : 0 < t := ht
    have hxt : x < x + t := lt_add_of_pos_right x htpos
    have hy : x + t ∈ Icc a B := ⟨hx.1.le.trans hxt.le, by linarith only [ht']⟩
    obtain ⟨hl, hu⟩ := profile_linear_bounds ha ⟨hx.1.le, hx.2.le⟩ hy hxt hm hmin
    rw [add_sub_cancel_left] at hl hu
    exact ⟨(le_div_iff₀ htpos).2 hl, (div_le_iff₀ htpos).2 hu⟩
  exact ⟨le_of_tendsto_of_tendsto tendsto_const_nhds hD (hDb.mono fun _ h => h.1),
    le_of_tendsto_of_tendsto hD tendsto_const_nhds (hDb.mono fun _ h => h.2)⟩

/-- Each positive compact width interval gives the stated uniform
finite-difference bounds and the same bounds on the negative derivative. -/
theorem profile_quantitative {a B : ℝ} (ha : 0 < a) (hB : a < B) :
    ∃ p ∈ Icc a B ×ˢ Icc a B,
      let m := phaseTriangleGap p.1 p.2
      IsMinOn (fun z : ℝ × ℝ => phaseTriangleGap z.1 z.2) (Icc a B ×ˢ Icc a B) p ∧ 0 < m ∧
        (∀ x ∈ Icc a B, ∀ y ∈ Icc a B, x < y →
          m / B * (y - x) ≤ profile x - profile y ∧
            profile x - profile y ≤ 4 * exp (-1) / a * (y - x)) ∧
        AbsolutelyContinuousOnInterval profile a B ∧
        ∀ᵐ x ∂volume.restrict (Ioo a B),
          m / B ≤ -deriv profile x ∧ -deriv profile x ≤ 4 * exp (-1) / a := by
  obtain ⟨p, hp, hmin, hpos⟩ := phaseGap_compact_min ha hB.le
  let m := phaseTriangleGap p.1 p.2
  have hmin' (z : ℝ × ℝ) (hz : z ∈ Icc a B ×ˢ Icc a B) : m ≤ phaseTriangleGap z.1 z.2 :=
    hmin hz
  have hac := profile_absolutelyContinuous ha hB.le
  refine ⟨p, hp, hmin, hpos, ?_, hac, ?_⟩
  · intro x hx y hy hxy
    exact profile_linear_bounds ha hx hy hxy hpos hmin'
  · rw [ae_restrict_iff' measurableSet_Ioo]
    filter_upwards [hac.ae_differentiableAt] with x hd hx
    have hxd := hd (by rw [uIcc_of_le hB.le]; exact Ioo_subset_Icc_self hx)
    exact profile_derivative_bounds_at ha hx hpos hmin' hxd


end
end D5.S3.Quantum.Analysis.Hankel.CauchyCell
