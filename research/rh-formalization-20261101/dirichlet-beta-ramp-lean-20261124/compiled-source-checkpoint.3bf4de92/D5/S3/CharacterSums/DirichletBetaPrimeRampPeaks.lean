import D5.S3.CharacterSums.DirichletBetaPrimeRamp
import D5.S3.CharacterSums.DirichletBetaWindowPeaks
import D5.S3.CharacterSums.DirichletBetaEndpointBound
import Mathlib.Order.LiminfLimsup

/-! Sharp upper peaks and eventual positivity of the centered, smoothed prime-only beta ramp. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter Set
open scoped Topology
open D5.S3.CharacterSums.DirichletRampEndpoint (gChi)
open D5.S3.CharacterSums.DirichletBetaZeroSeries (nontrivialZeros)
open D5.S3.CharacterSums.DirichletBetaZeroMass
  (criticalLineWeight criticalLineWeight_pos hasSum_criticalLineWeight_of_critical_line
    endpoint_mass_re_lt_two)
open D5.S3.CharacterSums.DirichletBetaWindowPeaks
  (normalizedBeta normalizedPrimeTail betaUpperMass betaOscillation
    normalizedBeta_sub_betaOscillation_tendsto_zero sharp_normalizedBeta_add_primeTail_peak)

namespace D5.S3.CharacterSums.DirichletBetaPrimeRamp

local notation "χ₄" => DirichletBetaGrowth.character
local notation "β" => DirichletBetaGrowth.beta

private theorem normalizedBeta_eq_div (t : ℝ) :
    normalizedBeta t = (gChi χ₄ (Real.exp t)).re / Real.sqrt (Real.exp t) := by
  rw [normalizedBeta, neg_div, Real.exp_neg, Real.exp_half, div_eq_inv_mul]

private theorem normalized_primeOnly_eq {t : ℝ} (ht : 0 ≤ t) :
    primeOnlyCenteredRamp (Real.exp t) / Real.sqrt (Real.exp t) =
      normalizedBeta t + normalizedPrimeTail t := by
  have h := congrArg (fun u : ℝ => u / Real.sqrt (Real.exp t))
    (primeOnlyCenteredRamp_sub_gChi_re (Real.one_le_exp_iff.mpr ht))
  change (primeOnlyCenteredRamp (Real.exp t) - (gChi χ₄ (Real.exp t)).re) /
    Real.sqrt (Real.exp t) = normalizedPrimeTail t at h
  rw [sub_div, ← normalizedBeta_eq_div] at h
  linarith only [h]

/-- The sharp upper peak of the prime-only ramp is approached at integer log times in
every sufficiently late window of sufficient width. The upper bound holds at every real
log time on the same tail. -/
theorem sharp_primeOnlyCenteredRamp_peak
    (hline : ∀ z : ℂ, β z = 0 → 0 < z.re → z.re < 1 → z.re = 1 / 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L T₀ : ℝ, 0 < L ∧ 0 ≤ T₀ ∧
      (∀ t : ℝ, T₀ ≤ t →
        primeOnlyCenteredRamp (Real.exp t) / Real.sqrt (Real.exp t) < betaUpperMass + 2 + ε) ∧
      (∀ T B : ℝ, T₀ ≤ T → L ≤ B → ∃ j : ℕ, (j : ℝ) ∈ Icc T (T + B) ∧
        |primeOnlyCenteredRamp (Real.exp j) / Real.sqrt (Real.exp j) -
          (betaUpperMass + 2)| < ε) := by
  obtain ⟨L, T₀, hL, hT₀, hUpper, hPeak⟩ :=
    sharp_normalizedBeta_add_primeTail_peak hline hε
  refine ⟨L, T₀, hL, hT₀, ?_, ?_⟩
  · intro t ht
    rw [normalized_primeOnly_eq (hT₀.trans ht)]
    exact hUpper t ht
  · intro T B hT hB
    obtain ⟨j, hj, hClose⟩ := hPeak T B hT hB
    refine ⟨j, hj, ?_⟩
    rw [normalized_primeOnly_eq (hT₀.trans (hT.trans hj.1))]
    exact hClose

/-- The centered, smoothed prime-only ramp is eventually bounded below by a positive
multiple of the square root, for real cutoffs. -/
theorem eventually_primeOnlyCenteredRamp_ge_sqrt
    (hline : ∀ z : ℂ, β z = 0 → 0 < z.re → z.re < 1 → z.re = 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ x : ℝ in atTop, c * Real.sqrt x ≤ primeOnlyCenteredRamp x := by
  have hW : betaUpperMass < 2 := endpoint_mass_re_lt_two
  let c : ℝ := (2 - betaUpperMass) / 2
  have hc : 0 < c := half_pos (sub_pos.mpr hW)
  refine ⟨c, hc, ?_⟩
  have absOscillation (t : ℝ) : |betaOscillation t| ≤ betaUpperMass := by
    let term (ρ : nontrivialZeros) : ℂ :=
      (criticalLineWeight ρ : ℂ) * (Circle.exp (t * (ρ.val : ℂ).im) : ℂ)
    change |(∑' ρ : nontrivialZeros, term ρ).re| ≤ betaUpperMass
    have hMass : HasSum criticalLineWeight betaUpperMass :=
      hasSum_criticalLineWeight_of_critical_line hline
    have hNorm : ‖∑' ρ : nontrivialZeros, term ρ‖ ≤ betaUpperMass := by
      refine tsum_of_norm_bounded hMass (fun ρ => ?_)
      simp only [term, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (criticalLineWeight_pos ρ).le, le_refl]
    exact (Complex.abs_re_le_norm _).trans hNorm
  have hCorrection := (Metric.tendsto_nhds.mp primeOnlyCenteredRamp_sub_gChi_re_root_limit)
    (c / 2) (half_pos hc)
  have hSpectral := Real.tendsto_log_atTop.eventually
    ((Metric.tendsto_nhds.mp (normalizedBeta_sub_betaOscillation_tendsto_zero hline))
      (c / 2) (half_pos hc))
  filter_upwards [eventually_ge_atTop (1 : ℝ), hCorrection, hSpectral] with x hx hTail hError
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hNormalized := normalizedBeta_eq_div (Real.log x)
  rw [Real.exp_log hx₀] at hNormalized
  rw [Real.dist_eq, abs_lt] at hTail
  rw [Real.dist_eq, sub_zero, abs_lt] at hError
  have hOsc := (abs_le.mp (absOscillation (Real.log x))).1
  apply (le_div_iff₀ (Real.sqrt_pos.mpr hx₀)).mp
  rw [← sub_add_cancel (primeOnlyCenteredRamp x) (gChi χ₄ x).re, add_div, ← hNormalized]
  dsimp only [c] at hTail hError ⊢
  linarith only [hTail.1, hError.1, hOsc]

/-- The square-root normalized prime-only ramp has the same sharp upper peak along real cutoffs. -/
theorem limsup_primeOnlyCenteredRamp_div_sqrt
    (hline : ∀ z : ℂ, β z = 0 → 0 < z.re → z.re < 1 → z.re = 1 / 2) :
    limsup (fun x : ℝ => primeOnlyCenteredRamp x / Real.sqrt x) atTop = betaUpperMass + 2 := by
  let F (x : ℝ) := primeOnlyCenteredRamp x / Real.sqrt x
  change limsup F atTop = _
  rw [← Real.map_exp_atTop, ← limsup_comp]
  have hUpper {y : ℝ} (hy : betaUpperMass + 2 < y) :
      ∀ᶠ t : ℝ in atTop, (F ∘ Real.exp) t < y := by
    obtain ⟨_, T₀, _, _, hUpper, _⟩ :=
      sharp_primeOnlyCenteredRamp_peak hline (sub_pos.mpr hy)
    refine eventually_atTop.mpr ⟨T₀, fun t ht => ?_⟩
    change primeOnlyCenteredRamp (Real.exp t) / Real.sqrt (Real.exp t) < y
    have h := hUpper t ht
    linarith only [h]
  have hBound : (atTop : Filter ℝ).IsBoundedUnder (· ≤ ·) (F ∘ Real.exp) :=
    ⟨betaUpperMass + 2 + 1, (hUpper (lt_add_of_pos_right _ zero_lt_one)).mono
      (fun _ ht => ht.le)⟩
  obtain ⟨c, _, hpos⟩ := eventually_primeOnlyCenteredRamp_ge_sqrt hline
  have hLower : ∀ᶠ t : ℝ in atTop, c ≤ (F ∘ Real.exp) t :=
    (Real.tendsto_exp_atTop.eventually hpos).mono fun t ht =>
      (le_div_iff₀ (Real.sqrt_pos.mpr (Real.exp_pos t))).mpr ht
  have hCobound := isCoboundedUnder_le_of_eventually_le atTop hLower
  refine le_antisymm ((limsup_le_iff hCobound hBound).mpr (fun _ hy => hUpper hy)) ?_
  refine (le_limsup_iff hCobound hBound).mpr ?_
  intro y hy
  obtain ⟨L, T₀, _, _, _, hPeak⟩ :=
    sharp_primeOnlyCenteredRamp_peak hline (sub_pos.mpr hy)
  refine frequently_atTop.mpr fun s => ?_
  obtain ⟨j, hj, hClose⟩ := hPeak (max T₀ s) L (le_max_left _ _) le_rfl
  refine ⟨(j : ℝ), (le_max_right T₀ s).trans hj.1, ?_⟩
  change y < primeOnlyCenteredRamp (Real.exp (j : ℝ)) / Real.sqrt (Real.exp (j : ℝ))
  have h := (abs_lt.mp hClose).1
  linarith only [h]

end D5.S3.CharacterSums.DirichletBetaPrimeRamp
