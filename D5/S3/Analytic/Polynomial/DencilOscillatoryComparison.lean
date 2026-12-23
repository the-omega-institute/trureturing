/- GID: D5/S3/Analytic/Polynomial/DencilOscillatoryComparison
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The Dencil oscillatory gain on the short and middle arcs. -/

module

public import D5.S3.Analytic.Polynomial.DencilOscillatoryCoefficients
import all D5.S3.Analytic.Polynomial.DencilSmoothEndpoint
import Mathlib.Topology.Algebra.Polynomial
import all D5.S3.Analytic.Polynomial.DencilSmoothDisk
import all D5.S3.Analytic.Polynomial.DencilOscillatoryCoefficients
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
The real oscillatory contribution is compared to its removable angular endpoint on three arcs.
-/

open Set Filter MeasureTheory intervalIntegral Complex
open scoped ComplexConjugate Topology

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

public noncomputable section

/-- The oscillatory part of the correlation in the normalization by (A^2 t ρ). -/
def normalizedBetaOscillatory (t : ℝ) (k : ℕ) (u : ℝ) : ℝ :=
  let n : ℝ := (k : ℝ) + 2
  let m := n + t
  (complexBetaAngle ((m * u : ℝ) : ℂ) * complexBetaOscillatoryK t k (u : ℂ)).im /
      (n * Real.sin u) -
    (t * betaRho t k / n ^ 2) * (complexBetaOscillatoryJ t k (u : ℂ)).re

/-- The oscillatory contribution at the removable angular endpoint. -/
def normalizedBetaOscillatoryAtZero (t : ℝ) (k : ℕ) : ℝ :=
  let n : ℝ := (k : ℝ) + 2
  let m := n + t
  (-(complexBetaOscillatoryK t k 0).re) * (m / n) +
    (complexBetaOscillatoryL t k 0).im / n -
    (t * betaRho t k / n ^ 2) * (complexBetaOscillatoryJ t k 0).re

private theorem complexBetaAngle_phase {u a : ℝ} (hu : 0 < u) (huπ : u < Real.pi) :
    complexBetaAngle (u : ℂ) ^ (a : ℂ) = complexBetaAngle ((a * u : ℝ) : ℂ) := by
  unfold complexBetaAngle
  rw [cpow_def_of_ne_zero (exp_ne_zero _), Complex.log_exp (by simp [mul_im]; linarith)
    (by simp [mul_im]; linarith [Real.pi_pos]), ofReal_mul]
  congr 1
  ring

/-- The normalized cross and quadratic terms of the existing beta correlation. -/
theorem normalizedBetaOscillatory_eq {t u : ℝ} {k : ℕ} (hu : 0 < u) (huπ : u < Real.pi) :
    let r := exp (-(u : ℂ) * I)
    let n : ℝ := (k : ℝ) + 2
    let H₁ := normalizedBetaHRadial t k r (fun _ => 1)
    let H₂ := normalizedBetaHRadial t k r (fun s => 1 - (s : ℂ))
    let y := 1 + (t : ℂ) * normalizedBetaGRadial t k r (fun _ => 1)
    let b := 1 + (t : ℂ) * normalizedBetaGRadial t k r (fun s => 1 - (s : ℂ))
    normalizedBetaOscillatory t k u =
      (r ^ ((n + t : ℝ) : ℂ) * (H₁ * conj b - H₂ * conj y)).im / (n * Real.sin u) -
        (t * betaRho t k / n ^ 2) * (H₁ * conj H₂).im / Real.sin u := by
  dsimp only
  obtain ⟨hK, hJ⟩ := complexBetaOscillatory_real (t := t) (k := k) hu huπ
  dsimp only [normalizedBetaOscillatory]
  rw [← complexBetaAngle_phase hu huπ, hK, hJ, ofReal_re]
  simp only [complexBetaAngle, mul_div_assoc]

private theorem normalizedBetaOscillatory_eq_centered {t u : ℝ} {k : ℕ}
    (hK₀ : (complexBetaOscillatoryK t k 0).im = 0) (hu : u ≠ 0)
    (hs : Real.sin u ≠ 0) :
    let n : ℝ := (k : ℝ) + 2
    let m := n + t
    normalizedBetaOscillatory t k u =
      -(complexBetaOscillatoryK t k 0).re * ((Real.sin (m * u) / Real.sin u) / n) +
        (complexBetaAngle ((m * u : ℝ) : ℂ) * complexBetaOscillatoryL t k (u : ℂ)).im / n -
        (t * betaRho t k / n ^ 2) * (complexBetaOscillatoryJ t k (u : ℂ)).re := by
  dsimp only
  let n : ℝ := (k : ℝ) + 2
  let m := n + t
  let v := complexBetaAngle ((m * u : ℝ) : ℂ)
  let K := complexBetaOscillatoryK t k
  let L := complexBetaOscillatoryL t k
  have hL : L (u : ℂ) = (K (u : ℂ) - K 0) / (Real.sin u : ℂ) := by
    dsimp only [L, complexBetaOscillatoryL]
    rw [dslope_div_sin_eq_quotient _ (ofReal_ne_zero.mpr hu),
      ofReal_sin]
  have hEq : K (u : ℂ) = K 0 + (Real.sin u : ℂ) * L (u : ℂ) := by
    rw [hL, mul_div_cancel₀ _ (ofReal_ne_zero.mpr hs)]
    ring
  have hIm : (v * K 0).im = -Real.sin (m * u) * (K 0).re := by
    dsimp only [v]
    rw [mul_im, hK₀, complexBetaAngle_real_im, mul_zero, zero_add]
  unfold normalizedBetaOscillatory
  change (v * K (u : ℂ)).im / (n * Real.sin u) - _ = _
  rw [hEq, mul_add, add_im, hIm, mul_left_comm v, im_ofReal_mul]
  congr 1
  change (-Real.sin (m * u) * (K 0).re + Real.sin u * (v * L (u : ℂ)).im) /
      (n * Real.sin u) =
    -(K 0).re * ((Real.sin (m * u) / Real.sin u) / n) + (v * L (u : ℂ)).im / n
  have hn : n ≠ 0 := by unfold n; positivity
  field_simp [hs, hn]

private theorem oscillatory_endpoint_limit_of_degree {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 59 ≤ k) :
    Tendsto (normalizedBetaOscillatory t k) (𝓝[≠] 0) (𝓝 (normalizedBetaOscillatoryAtZero t k)) := by
  let n : ℝ := (k : ℝ) + 2
  let m := n + t
  have hK := (oscillatoryK_zero_bounds ht ht₁ hk).1
  have hL := differentiableOn_dslope_div_sin
    (differentiableOn_betaOscillatoryK ht ht₁ (show 0 < k by omega))
  have hJ := differentiableOn_dslope_div_sin (differentiableOn_betaQuadraticNumerator ht ht₁ k)
  have hU : Metric.ball (0 : ℂ) (Real.pi / 2) ∈ 𝓝 (0 : ℂ) :=
    Metric.ball_mem_nhds _ Real.pi_div_two_pos
  have hcL : ContinuousAt (complexBetaOscillatoryL t k) 0 :=
    (hL.continuousOn 0 (mem_of_mem_nhds hU)).continuousAt hU
  have hcJ : ContinuousAt (complexBetaOscillatoryJ t k) 0 :=
    (hJ.continuousOn 0 (mem_of_mem_nhds hU)).continuousAt hU
  have hsin : HasDerivAt (fun u : ℝ => Real.sin (m * u)) m 0 := by
    simpa [Function.comp_def] using
      (Real.hasDerivAt_sin (m * 0)).comp 0 ((hasDerivAt_id (0 : ℝ)).const_mul m)
  have htSin := hasDerivAt_div_sin_limit hsin (by simp)
  have hReal := continuous_ofReal.continuousAt (x := (0 : ℝ))
  have hE : ContinuousAt (fun u : ℝ =>
      (complexBetaAngle ((m * u : ℝ) : ℂ) * complexBetaOscillatoryL t k (u : ℂ)).im) 0 := by
    have hA : Continuous (fun u : ℝ => complexBetaAngle ((m * u : ℝ) : ℂ)) := by
      unfold complexBetaAngle
      fun_prop
    exact continuous_im.continuousAt.comp
      (hA.continuousAt.mul (hcL.comp_of_eq hReal ofReal_zero))
  have hJ' : ContinuousAt (fun u : ℝ => (complexBetaOscillatoryJ t k (u : ℂ)).re) 0 :=
    continuous_re.continuousAt.comp (hcJ.comp_of_eq hReal ofReal_zero)
  have hLim := (((htSin.div_const n).const_mul (-(complexBetaOscillatoryK t k 0).re)).add
    (hE.continuousWithinAt.tendsto.div_const n)).sub
    (hJ'.continuousWithinAt.tendsto.const_mul (t * betaRho t k / n ^ 2))
  have hh : complexBetaAngle ((m * (0 : ℝ) : ℝ) : ℂ) = 1 := by simp [complexBetaAngle]
  rw [hh, one_mul, ofReal_zero] at hLim
  change Tendsto _ _ (𝓝 (normalizedBetaOscillatoryAtZero t k)) at hLim
  apply hLim.congr'
  have hπ : ∀ᶠ u : ℝ in 𝓝[≠] 0, u ∈ Ioo (-Real.pi) Real.pi :=
    nhdsWithin_le_nhds (Ioo_mem_nhds (by linarith [Real.pi_pos]) Real.pi_pos)
  filter_upwards [hπ, self_mem_nhdsWithin (s := ({0} : Set ℝ)ᶜ)] with u hπu hne
  have hs : Real.sin u ≠ 0 := fun h => hne ((Real.sin_eq_zero_iff_of_lt_of_lt hπu.1 hπu.2).mp h)
  exact (normalizedBetaOscillatory_eq_centered hK hne hs).symm

private theorem oscillatory_endpoint_limit_ge_113 {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 111 ≤ k) :
    Tendsto (normalizedBetaOscillatory t k) (𝓝[≠] 0) (𝓝 (normalizedBetaOscillatoryAtZero t k)) :=
  oscillatory_endpoint_limit_of_degree ht ht₁ (by omega : 59 ≤ k)

private theorem oscillatory_endpoint_limit {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 115 ≤ k) :
    Tendsto (normalizedBetaOscillatory t k) (𝓝[≠] 0) (𝓝 (normalizedBetaOscillatoryAtZero t k)) := by
  exact oscillatory_endpoint_limit_of_degree ht ht₁ (by omega : 59 ≤ k)

private theorem Q_div_eq_smooth_add_oscillatory_on_arc {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : Odd k) (hu : 0 < u) (huπ : u < Real.pi) :
    (Q (1 + t) (k + 2)).eval (-Real.cos u) /
      (normalizer (1 + t) (k + 2) ^ 2 * t * betaRho t k) =
        normalizedBetaSmoothCorrelation t k u / betaRho t k + normalizedBetaOscillatory t k u := by
  have h := Q_div_eq_normalizedBetaCorrelation t ht ht₁ k hk hu huπ
  have hosc := normalizedBetaOscillatory_eq (t := t) (k := k) hu huπ
  dsimp only at h hosc
  rw [h, hosc]
  unfold normalizedBetaSmoothCorrelation
  ring

private theorem Q_div_at_endpoint_eq_of_oscillatory_limit {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 0 < k) (hkOdd : Odd k)
    (hOsc : Tendsto (normalizedBetaOscillatory t k) (𝓝[≠] 0)
      (𝓝 (normalizedBetaOscillatoryAtZero t k))) :
    (Q (1 + t) (k + 2)).eval (-1) / (normalizer (1 + t) (k + 2) ^ 2 * t * betaRho t k) =
      (betaD t k * limitingCorrelationIntegral t (-1) + normalizedBetaSmoothErrorAtZero t k) /
        betaRho t k + normalizedBetaOscillatoryAtZero t k := by
  let A := normalizer (1 + t) (k + 2) ^ 2 * t * betaRho t k
  have hright : (𝓝[>] (0 : ℝ)) ≤ 𝓝[≠] 0 := nhdsGT_le_nhdsNE 0
  have hArc : ∀ᶠ u : ℝ in 𝓝[>] 0, u ∈ Ioo 0 Real.pi := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),
      (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0) (Iio_mem_nhds Real.pi_pos)] with u hu huπ
    exact ⟨hu, huπ⟩
  have hL := ((tendsto_analyticLimitingCorrelation_endpoint t ht ht₁).mono_left hright).congr'
    (f₂ := fun u : ℝ => limitingCorrelationIntegral t (-Real.cos u)) (by
      filter_upwards [hArc] with u hu
      rw [analyticLimitingCorrelation_eq_integral t ht ht₁ (θ := Real.pi - u)
        (by simpa only [Real.sin_pi_sub] using (Real.sin_pos_of_pos_of_lt_pi hu.1 hu.2).ne'),
        Real.cos_pi_sub])
  have hΔ := (tendsto_normalizedBetaSmoothError_endpoint ht ht₁ hk).mono_left
    hright
  have hC := ((hL.const_mul (betaD t k)).add hΔ).congr'
    (f₂ := normalizedBetaSmoothCorrelation t k) (Filter.Eventually.of_forall fun u => by ring)
  have hO := hOsc.mono_left hright
  have hNormalized := ((hC.div_const (betaRho t k)).add hO).congr'
    (f₂ := fun u : ℝ => (Q (1 + t) (k + 2)).eval (-Real.cos u) / A) (by
      filter_upwards [hArc] with u hu
      exact (Q_div_eq_smooth_add_oscillatory_on_arc ht ht₁ hkOdd hu.1 hu.2).symm)
  have hCont : Continuous (fun u : ℝ => (Q (1 + t) (k + 2)).eval (-Real.cos u) / A) :=
    ((Q (1 + t) (k + 2)).continuous.comp Real.continuous_cos.neg).div_const _
  have hEval := (hCont.continuousAt (x := (0 : ℝ))).tendsto.mono_left
    (nhdsWithin_le_nhds : 𝓝[>] (0 : ℝ) ≤ 𝓝 0)
  simpa only [A, Real.cos_zero] using tendsto_nhds_unique hEval hNormalized

private theorem middle_arc_gain_of_budget {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 59 ≤ k) (hu : 0 < u) (huπ : u < Real.pi) (hc : |Real.cos u| ≤ 3 / 4)
    {c : ℝ} (hcBudget : c ≤ 207 / 1000 - (883 / 100) / ((k : ℝ) + 2) - 10 / ((k : ℝ)+2)^3) :
    c + normalizedBetaOscillatoryAtZero t k < normalizedBetaOscillatory t k u := by
  let n : ℝ := (k : ℝ) + 2
  let a := t * betaRho t k
  have hρ := (beta_normalizer_bounds t ht ht₁ k).2.2
  have ha : 0 ≤ a := mul_nonneg ht.le hρ.1.le
  have ha₁ : a ≤ 1 := (mul_le_of_le_one_right ht.le hρ.2.le).trans ht₁.le
  have hkR : (59 : ℝ) ≤ k := by exact_mod_cast hk
  have hn : 61 ≤ n := by dsimp [n]; linarith
  have hn₀ : 0 < n := by linarith
  have hf : 207 / 1000 < (complexBetaOscillatoryK t k 0).re := (oscillatoryK_zero_bounds ht ht₁ hk).2.1
  have hMain : 207 / 1000 < (complexBetaOscillatoryK t k 0).re * ((n + t) / n) :=
    hf.trans_le (le_mul_of_one_le_right (by linarith) ((le_div_iff₀ hn₀).mpr (by linarith)))
  obtain ⟨_, hJ₀⟩ := oscillatoryQuotients_disk_bounds ht ht₁ hk (z := 0) (by simp)
  obtain ⟨_, _, hK, hJ, _⟩ := oscillatory_real_arc_bounds ht ht₁ hk hu huπ hc
  have hs := Real.sin_pos_of_pos_of_lt_pi hu huπ
  have hs' : 33 / 50 < Real.sin u := by
    have hcs : Real.cos u ^ 2 ≤ (3 / 4) ^ 2 := by
      simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hc 2
    by_contra! h
    have hsq := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ 33 / 50 + Real.sin u by positivity)
    nlinarith only [hcs, hsq, Real.sin_sq_add_cos_sq u]
  let P := complexBetaAngle ((((n + t) * u : ℝ)) : ℂ) * complexBetaOscillatoryK t k (u : ℂ)
  have hP : -((42 / 10) / (33 / 50)) / n < P.im / (n * Real.sin u) := by
    have hAP : |P.im| ≤ ‖complexBetaOscillatoryK t k (u : ℂ)‖ := by
      refine (abs_im_le_norm P).trans_eq ?_
      dsimp only [P]
      rw [norm_mul, norm_complexBetaAngle_real, one_mul]
    have h : -(42 / 10 : ℝ) < P.im := by linarith [(abs_le.mp hAP).1]
    calc
      _ ≤ -(42 / 10 : ℝ) / (n * Real.sin u) := by
        simp only [neg_div, neg_le_neg_iff]
        have he : (42 / 10 : ℝ) / (n * Real.sin u) = (42 / 10) / Real.sin u / n := by
          simp only [div_div, mul_assoc, mul_comm n (Real.sin u)]
        rw [he]
        exact div_le_div_of_nonneg_right
          (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs'.le) hn₀.le
      _ < _ := div_lt_div_of_pos_right h (mul_pos hn₀ hs)
  have hB : (complexBetaOscillatoryL t k 0).im / n ≤ (49 / 20) / n :=
    div_le_div_of_nonneg_right ((im_le_norm _).trans (norm_oscillatoryL_zero_le ht ht₁ hk)) hn₀.le
  have hD : (complexBetaOscillatoryJ t k (u : ℂ)).re -
      (complexBetaOscillatoryJ t k 0).re ≤ (10 : ℝ) / n := by
    have hh := (abs_re_le_norm _).trans hJ.le
    have hh₀ := (abs_re_le_norm _).trans hJ₀
    have hden := (div_le_div_iff_of_pos_right hn₀).mpr (show (82 / 10 : ℝ) + 5 / 4 ≤ 10 by norm_num)
    rw [add_div] at hden
    linarith [(abs_le.mp hh).2, (abs_le.mp hh₀).1]
  have hQuad := mul_le_mul_of_nonneg_left hD (show 0 ≤ a / n ^ 2 by positivity)
  have hQuad' : (a / n ^ 2) * (10 / n) ≤ 10 / n ^ 3 := by
    calc
      _ ≤ (1 / n ^ 2) * (10 / n) := by gcongr
      _ = _ := by rw [div_mul_div_comm, one_mul, ← pow_succ]
  have hNum : c ≤ 207 / 1000 - (883 / 100 : ℝ) / n - 10 / n^3 := hcBudget
  have hScale : (42 / 10 : ℝ) / (33 / 50) / n + (49 / 20) / n ≤ (883 / 100) / n := by
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by norm_num) hn₀.le
  change c + (-(complexBetaOscillatoryK t k 0).re * ((n + t) / n) +
      (complexBetaOscillatoryL t k 0).im / n -
      (a / n ^ 2) * (complexBetaOscillatoryJ t k 0).re) <
    P.im / (n * Real.sin u) - (a / n ^ 2) * (complexBetaOscillatoryJ t k (u : ℂ)).re
  have hQuadBound := hQuad.trans hQuad'
  rw [mul_sub] at hQuadBound
  rw [neg_div] at hP
  linarith only [hMain, hP, hB, hQuadBound, hNum, hScale]

private theorem middle_arc_gain {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 111 ≤ k) (hu : 0 < u) (huπ : u < Real.pi) (hc : |Real.cos u| ≤ 3 / 4) :
    1 / 10 + normalizedBetaOscillatoryAtZero t k < normalizedBetaOscillatory t k u := by
  apply middle_arc_gain_of_budget ht ht₁ (by omega : 59 ≤ k) hu huπ hc
  have hn : (113:ℝ) ≤ (k:ℝ)+2 := by exact_mod_cast (show 113 ≤ k+2 by omega)
  have h₁ : (883/100:ℝ)/((k:ℝ)+2) ≤ (883/100)/113 := by gcongr
  have h₂ : (10:ℝ)/((k:ℝ)+2)^3 ≤ 10/113^3 := by gcongr
  -- The stronger endpoint bound at 113 uses the same lower-coefficient estimate.
  linarith

private theorem sin_ge_ten_elevenths_mul {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 73 / 100) :
    (10 / 11) * u ≤ Real.sin u := by
  have hsq : u ^ 2 ≤ (73 / 100 : ℝ) ^ 2 := by gcongr
  have h := mul_le_mul_of_nonneg_right hsq hu
  linarith [Real.sin_ge_sub_cube hu]

private theorem cos_le_quartic {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  let f (v : ℝ) := 1 - v ^ 2 / 2 + v ^ 4 / 24 - Real.cos v
  have hd (v : ℝ) : HasDerivAt f (Real.sin v - (v - v ^ 3 / 6)) v := by
    unfold f
    convert ((hasDerivAt_const v (1 : ℝ)).sub ((hasDerivAt_pow 2 v).div_const 2) |>.add
      ((hasDerivAt_pow 4 v).div_const 24) |>.sub (Real.hasDerivAt_cos v)) using 1
    ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun v _ => (hd v).continuousAt.continuousWithinAt)
      (fun v _ => (hd v).hasDerivWithinAt)
    intro v hv
    exact sub_nonneg.mpr (Real.sin_ge_sub_cube (interior_subset hv))
  have h := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show x ∈ Ici 0 from hx) hx
  simpa [f] using h

private theorem angle_le_short_arc_of_cos_ge {u : ℝ} (huπ : u ≤ Real.pi)
    (hc : 3 / 4 ≤ Real.cos u) : u ≤ 73 / 100 := by
  by_contra! h
  have hcos := Real.cos_lt_cos_of_nonneg_of_le_pi (by norm_num) huπ h
  have hlim := cos_le_quartic (x := 73 / 100) (by norm_num)
  linarith

private theorem sin_le_quintic {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  let f (v : ℝ) := v - v ^ 3 / 6 + v ^ 5 / 120 - Real.sin v
  have hd (v : ℝ) :
      HasDerivAt f (1 - v ^ 2 / 2 + v ^ 4 / 24 - Real.cos v) v := by
    unfold f
    convert ((hasDerivAt_id v).fun_sub ((hasDerivAt_pow 3 v).div_const 6) |>.add
      ((hasDerivAt_pow 5 v).div_const 120) |>.sub (Real.hasDerivAt_sin v)) using 1
    · ext w
      rfl
    · norm_num
      ring
  have hm : MonotoneOn f (Ici 0) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici _)
      (fun v _ => (hd v).continuousAt.continuousWithinAt)
      (fun v _ => (hd v).hasDerivWithinAt)
    intro v hv
    exact sub_nonneg.mpr (cos_le_quartic (interior_subset hv))
  have h := hm (show (0 : ℝ) ∈ Ici 0 from le_rfl) (show x ∈ Ici 0 from hx) hx
  have hs : 0 ≤ x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x := by simpa [f] using h
  exact sub_nonneg.mp hs

private theorem sin_le_cubic_of_le_two {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 2) :
    Real.sin x ≤ x - (2 / 15) * x ^ 3 := by
  have hx2 : x ^ 2 ≤ (2 : ℝ) ^ 2 := by gcongr
  nlinarith only [sin_le_quintic hx,
    mul_le_mul_of_nonneg_right hx2 (show 0 ≤ x ^ 3 by positivity)]

private theorem second_short_arc_gain {t u gain : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 75 ≤ k)
    (hu : 2 / ((k : ℝ) + 2 + t) ≤ u) (hu' : u ≤ 73 / 100)
    (hgain₀ : gain ≤ (complexBetaOscillatoryK t k 0).re * (13 / 25)) :
    let n : ℝ := (k : ℝ) + 2
    gain - (169 / 20) / n - (5 / 2) / n ^ 3 ≤
      normalizedBetaOscillatory t k u - normalizedBetaOscillatoryAtZero t k := by
  let n : ℝ := (k : ℝ) + 2
  let m := n + t
  let A := (complexBetaOscillatoryK t k 0).re
  let a := t * betaRho t k
  have hn : 0 < n := by dsimp [n]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hu₀ : 0 < u := (div_pos (by norm_num) hm).trans_le hu
  have hs := Real.sin_pos_of_pos_of_lt_pi hu₀ (by linarith [Real.pi_gt_three])
  have hA : 0 ≤ A := (by norm_num : (0 : ℝ) ≤ 207 / 1000).trans
    (oscillatoryK_zero_bounds ht ht₁ (by omega : 59 ≤ k)).2.1.le
  have hρ := (beta_normalizer_bounds t ht ht₁ k).2.2
  have ha : 0 ≤ a := mul_nonneg ht.le hρ.1.le
  have ha₁ : a ≤ 1 := (mul_le_of_le_one_right ht.le hρ.2.le).trans ht₁.le
  have hmain : gain ≤ A * ((m - Real.sin (m * u) / Real.sin u) / n) := by
    have hmu : 2 ≤ m * u := by rw [mul_comm]; exact (div_le_iff₀ hm).mp hu
    have hratio : Real.sin (m * u) / Real.sin u ≤ (12 / 25) * m := by
      apply (div_le_iff₀ hs).mpr
      by_cases hphase : m * u ≤ Real.pi
      · have hsin₂ : Real.sin (m * u) ≤ 14 / 15 := by
          have h := Real.sin_le_sin_of_le_of_le_pi_div_two
            (x := Real.pi - m * u) (y := Real.pi - 2)
            (by linarith) (by linarith [Real.pi_lt_d2]) (by linarith)
          rw [Real.sin_pi_sub, Real.sin_pi_sub] at h
          exact h.trans ((sin_le_quintic (x := 2) (by norm_num)).trans (by norm_num))
        have hm₁ : 77 ≤ m := by
          have hkR : (75 : ℝ) ≤ k := by exact_mod_cast hk
          dsimp [m, n]
          linarith
        have hu₁ : u ≤ 1 / 4 := by
          have h := mul_le_mul_of_nonneg_right hm₁ hu₀.le
          linarith [Real.pi_lt_d2]
        have hsq : u ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by gcongr
        have hsin : (50 / 51) * u ≤ Real.sin u := by
          nlinarith only [mul_le_mul_of_nonneg_right hsq hu₀.le, Real.sin_ge_sub_cube hu₀.le, hu₀]
        have h := mul_le_mul_of_nonneg_left hsin hm.le
        linarith only [hsin₂, h, hmu]
      · have h := mul_le_mul_of_nonneg_left (sin_ge_ten_elevenths_mul hu₀.le hu') hm.le
        linarith only [h, le_of_not_ge hphase, Real.pi_gt_three, Real.sin_le_one (m * u)]
    have hgain : (13 / 25 : ℝ) ≤ (m - Real.sin (m * u) / Real.sin u) / n := by
      apply (le_div_iff₀ hn).mpr
      dsimp [m] at hratio ⊢
      linarith
    exact hgain₀.trans (mul_le_mul_of_nonneg_left hgain hA)
  have hU : ‖(u : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_of_nonneg hu₀.le]; linarith
  obtain ⟨hL, hJ⟩ := oscillatoryQuotients_disk_bounds ht ht₁ (by omega : 59 ≤ k) hU
  obtain ⟨_, hJ₀⟩ := oscillatoryQuotients_disk_bounds ht ht₁ (by omega : 59 ≤ k) (z := 0) (by simp)
  let P := complexBetaAngle ((m * u : ℝ) : ℂ) * complexBetaOscillatoryL t k (u : ℂ)
  have hP : ‖P‖ ≤ 6 := by
    dsimp only [P]
    rw [norm_mul, norm_complexBetaAngle_real, one_mul]
    exact hL.le
  have hcross : -((169 / 20) / n) ≤ (P.im - (complexBetaOscillatoryL t k 0).im) / n := by
    rw [← neg_div]
    apply div_le_div_of_nonneg_right _ hn.le
    linarith only [(abs_le.mp ((abs_im_le_norm P).trans hP)).1,
      (im_le_norm _).trans (norm_oscillatoryL_zero_le ht ht₁ (by omega : 59 ≤ k))]
  have hj : (complexBetaOscillatoryJ t k (u : ℂ)).re -
      (complexBetaOscillatoryJ t k 0).re ≤ (5 / 2) / n := by
    have hb := (abs_le.mp ((abs_re_le_norm _).trans hJ)).2
    have hb₀ := (abs_le.mp ((abs_re_le_norm _).trans hJ₀)).1
    have he : (5 / 2 : ℝ) / n = (5 / 4) / n + (5 / 4) / n := by
      rw [← add_div]
      norm_num
    rw [he]
    linarith only [hb, hb₀]
  have hquad : (a / n ^ 2) * ((complexBetaOscillatoryJ t k (u : ℂ)).re -
      (complexBetaOscillatoryJ t k 0).re) ≤ (5 / 2) / n ^ 3 := by
    refine (mul_le_mul_of_nonneg_left hj (by positivity)).trans ?_
    calc
      _ ≤ (1 / n ^ 2) * ((5 / 2) / n) := by gcongr
      _ = _ := by rw [div_mul_div_comm, one_mul, ← pow_succ]
  rw [normalizedBetaOscillatory_eq_centered (oscillatoryK_zero_bounds ht ht₁ (by omega : 59 ≤ k)).1
    hu₀.ne' hs.ne']
  change _ ≤ -A * ((Real.sin (m * u) / Real.sin u) / n) + P.im / n -
      (a / n ^ 2) * (complexBetaOscillatoryJ t k (u : ℂ)).re -
    (-A * (m / n) + (complexBetaOscillatoryL t k 0).im / n -
      (a / n ^ 2) * (complexBetaOscillatoryJ t k 0).re)
  rw [sub_div, mul_sub] at hmain
  rw [sub_div] at hcross
  rw [mul_sub] at hquad
  linarith only [hmain, hcross, hquad]

private theorem secondaryPhase {m n u : ℝ} (hn : 61 ≤ n) (hm : n ≤ m)
    (hu : 0 < u) (hu' : u ≤ 73 / 100) (hmu : 2 ≤ m * u) :
    (m * u ≤ 4 → (49 / 100 : ℝ) ≤ (m - Real.sin (m*u) / Real.sin u) / n) ∧
    (4 ≤ m * u → (29 / 40 : ℝ) ≤ (m - Real.sin (m*u) / Real.sin u) / n) := by
  have hn' : 0 < n := by linarith
  have hm' : 0 < m := by linarith
  have hs := Real.sin_pos_of_pos_of_lt_pi hu (by linarith [Real.pi_gt_three])
  have hunit := Real.sin_le_one (m * u)
  have hcube := Real.sin_ge_sub_cube hu.le
  constructor
  · intro hphase
    have huSmall : u ≤ 1 / 4 := by
      linarith only [hphase, mul_le_mul_of_nonneg_right (show 61 ≤ m by linarith) hu.le]
    have hsq : u ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by gcongr
    have hl : (50 / 51) * u ≤ Real.sin u := by
      nlinarith only [hcube, mul_le_mul_of_nonneg_right hsq hu.le, hu]
    have hratio : Real.sin (m*u) / Real.sin u ≤ 51 / 100 * m := by
      apply (div_le_iff₀ hs).mpr
      linarith only [hunit, mul_le_mul_of_nonneg_left hl hm'.le, hmu]
    apply (le_div_iff₀ hn').mpr
    linarith
  · intro hphase
    have hsq : u ^ 2 ≤ (73 / 100 : ℝ) ^ 2 := by gcongr
    have hl : (10 / 11) * u ≤ Real.sin u := by
      nlinarith only [hcube, mul_le_mul_of_nonneg_right hsq hu.le, hu]
    have hratio : Real.sin (m*u) / Real.sin u ≤ 11 / 40 * m := by
      apply (div_le_iff₀ hs).mpr
      linarith only [hunit, mul_le_mul_of_nonneg_left hl hm'.le, hphase]
    apply (le_div_iff₀ hn').mpr
    linarith

private theorem localCross {p L U : ℂ} (hp : ‖p‖ = 1) {u : ℝ}
    (hz : ‖L‖ ≤ 49 / 20) (hd : ‖U - L‖ ≤ 8 * u) :
    -((49 / 10) + 8 * u) ≤ (p * U).im - L.im := by
  have hdiff : ‖U‖ ≤ ‖U - L‖ + ‖L‖ := by
    simpa only [sub_add_cancel] using norm_add_le (U-L) L
  have hprod : ‖p * U‖ = ‖U‖ := by rw [norm_mul, hp, one_mul]
  have hpIm := (abs_le.mp (abs_im_le_norm (p * U))).1
  rw [hprod] at hpIm
  linarith only [hpIm, im_le_norm L, hz, hd, hdiff]

private theorem secondaryBudget {m n u A X : ℝ} (hn : 61 ≤ n) (hm : n ≤ m)
    (hu : 0 < u) (hu' : u ≤ 73 / 100) (hmu : 2 ≤ m * u) (hA : 207 / 1000 ≤ A)
    (hcNear : m * u ≤ 4 → -((49 / 10) + 8 * u) ≤ X)
    (hcFar : 4 ≤ m * u → -(169 / 20) ≤ X) :
    (1 / 200 : ℝ) ≤ A * ((m - Real.sin (m*u) / Real.sin u) / n) +
      X/n - (5/2)/n^3 := by
  have hnp : 0 < n := by linarith
  have hj : (5/2 : ℝ)/n^3 ≤ (5/2)/61^3 := by gcongr
  obtain ⟨hnear, hfar⟩ := secondaryPhase hn hm hu hu' hmu
  rcases le_total (m*u) 4 with hi | hi
  · have huSmall : u ≤ 4/61 := by
      linarith only [hi, mul_le_mul_of_nonneg_right (show 61 ≤ m by linarith) hu.le]
    have hc : -(49/10 + 8*(4/61 : ℝ)) / 61 ≤ X/n := by
      apply (le_div_iff₀ hnp).mpr
      linarith only [hcNear hi, huSmall, hn]
    have ha := mul_le_mul hA (hnear hi) (by norm_num) (show 0 ≤ A by linarith)
    linarith only [hc, ha, hj]
  · have hc : -(169/20 : ℝ)/61 ≤ X/n := by
      apply (le_div_iff₀ hnp).mpr
      linarith only [hcFar hi, hn]
    have ha := mul_le_mul hA (hfar hi) (by norm_num) (show 0 ≤ A by linarith)
    linarith only [hc, ha, hj]

private theorem second_short_arc_split_gain {t u : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 59 ≤ k)
    (hu : 2 / ((k : ℝ) + 2 + t) ≤ u) (hu' : u ≤ 73 / 100)
    :
    (1/200 : ℝ) ≤
      normalizedBetaOscillatory t k u - normalizedBetaOscillatoryAtZero t k := by
  let n : ℝ := (k : ℝ) + 2
  let m := n + t
  let A := (complexBetaOscillatoryK t k 0).re
  let a := t * betaRho t k
  have hn : 0 < n := by dsimp [n]; positivity
  have hm : 0 < m := by dsimp [m]; positivity
  have hu₀ : 0 < u := (div_pos (by norm_num) hm).trans_le hu
  have hs := Real.sin_pos_of_pos_of_lt_pi hu₀ (by linarith [Real.pi_gt_three])
  have hρ := (beta_normalizer_bounds t ht ht₁ k).2.2
  have ha : 0 ≤ a := mul_nonneg ht.le hρ.1.le
  have ha₁ : a ≤ 1 := (mul_le_of_le_one_right ht.le hρ.2.le).trans ht₁.le
  have hU : ‖(u : ℂ)‖ ≤ 1 := by rw [norm_real, Real.norm_of_nonneg hu₀.le]; linarith
  obtain ⟨hL, hJ⟩ := oscillatoryQuotients_disk_bounds ht ht₁ hk hU
  obtain ⟨_, hJ₀⟩ := oscillatoryQuotients_disk_bounds ht ht₁ hk (z := 0) (by simp)
  let P := complexBetaAngle ((m * u : ℝ) : ℂ) * complexBetaOscillatoryL t k (u : ℂ)
  have hP : ‖P‖ ≤ 6 := by
    dsimp only [P]
    rw [norm_mul, norm_complexBetaAngle_real, one_mul]
    exact hL.le
  have hn61 : 61 ≤ n := by dsimp [n]; exact_mod_cast (show 61 ≤ k+2 by omega)
  have hmn : n ≤ m := by dsimp [m]; linarith
  have hmu : 2 ≤ m*u := (div_le_iff₀ hm).mp hu |> fun h => by simpa [mul_comm] using h
  have hNear (hh : m*u ≤ 4) :
      -(49/10 + 8*u) ≤ P.im - (complexBetaOscillatoryL t k 0).im := by
    let L := complexBetaOscillatoryL t k
    have hU4 : u ≤ 4 / m := (le_div_iff₀ hm).mpr (by simpa [mul_comm] using hh)
    have hL' := differentiableOn_dslope_div_sin
      (differentiableOn_betaOscillatoryK ht ht₁ (show 0 < k by omega))
    have hd (w : ℝ) (hw : w ∈ Icc 0 u) :
        HasDerivWithinAt (fun z : ℝ => L (z : ℂ)) (deriv L (w : ℂ)) (Icc 0 u) w := by
      have hmem : (w : ℂ) ∈ Metric.ball (0 : ℂ) (Real.pi/2) := by
        rw [Metric.mem_ball, dist_zero_right, norm_real, Real.norm_of_nonneg hw.1]
        linarith [hw.2,Real.pi_gt_three]
      exact ((hL'.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt.comp_ofReal).hasDerivWithinAt
    have hdist : ‖L (u : ℂ) - L 0‖ ≤ 8*u := by
      simpa using norm_image_sub_le_of_norm_deriv_le_segment' hd
        (fun w hw => (oscillatory_derivative_bounds ht ht₁ hk hw.1 (hw.2.le.trans hU4)).1)
        u (right_mem_Icc.mpr hu₀.le)
    exact localCross (norm_complexBetaAngle_real _) (norm_oscillatoryL_zero_le ht ht₁ hk) hdist
  have hFar : -(169/20 : ℝ) ≤ P.im - (complexBetaOscillatoryL t k 0).im := by
    linarith only [(abs_le.mp ((abs_im_le_norm P).trans hP)).1,
      (im_le_norm _).trans (norm_oscillatoryL_zero_le ht ht₁ hk)]
  have budget := secondaryBudget hn61 hmn hu₀ hu' hmu
    (oscillatoryK_zero_bounds ht ht₁ hk).2.1.le hNear (fun _ => hFar)
  have hj : (complexBetaOscillatoryJ t k (u : ℂ)).re -
      (complexBetaOscillatoryJ t k 0).re ≤ (5 / 2) / n := by
    have hb := (abs_le.mp ((abs_re_le_norm _).trans hJ)).2
    have hb₀ := (abs_le.mp ((abs_re_le_norm _).trans hJ₀)).1
    have he : (5 / 2 : ℝ) / n = (5 / 4) / n + (5 / 4) / n := by
      rw [← add_div]
      norm_num
    rw [he]
    linarith only [hb, hb₀]
  have hquad : (a / n ^ 2) * ((complexBetaOscillatoryJ t k (u : ℂ)).re -
      (complexBetaOscillatoryJ t k 0).re) ≤ (5 / 2) / n ^ 3 := by
    refine (mul_le_mul_of_nonneg_left hj (by positivity)).trans ?_
    calc
      _ ≤ (1 / n ^ 2) * ((5 / 2) / n) := by gcongr
      _ = _ := by rw [div_mul_div_comm, one_mul, ← pow_succ]
  rw [normalizedBetaOscillatory_eq_centered (oscillatoryK_zero_bounds ht ht₁ hk).1
    hu₀.ne' hs.ne']
  change _ ≤ -A * ((Real.sin (m * u) / Real.sin u) / n) + P.im / n -
      (a / n ^ 2) * (complexBetaOscillatoryJ t k (u : ℂ)).re -
    (-A * (m / n) + (complexBetaOscillatoryL t k 0).im / n -
      (a / n ^ 2) * (complexBetaOscillatoryJ t k 0).re)
  change (1/200 : ℝ) ≤ A * ((m - Real.sin (m * u) / Real.sin u) / n) +
    (P.im - (complexBetaOscillatoryL t k 0).im)/n - (5/2)/n^3 at budget
  rw [sub_div, mul_sub] at budget
  rw [sub_div] at budget
  rw [mul_sub] at hquad
  linarith only [budget,hquad]

private theorem oscillatory_sine_gain {n m u : ℝ} (hn : 61 ≤ n) (hm : n ≤ m)
    (hu : 0 < u) (hu' : m * u ≤ 2) :
    (133 / 1000) * n ^ 2 * u ^ 2 ≤ (m - Real.sin (m * u) / Real.sin u) / n := by
  have hn₀ : 0 < n := by linarith
  have hm₀ : 0 < m := hn₀.trans_le hm
  have huπ : u < Real.pi := by
    have h := mul_le_mul_of_nonneg_right (show 1 ≤ m by linarith) hu.le
    linarith [Real.pi_gt_three]
  have hs := Real.sin_pos_of_pos_of_lt_pi hu huπ
  have h₁ := mul_le_mul_of_nonneg_left (Real.sin_ge_sub_cube hu.le) hm₀.le
  have h₂ := sin_le_cubic_of_le_two (mul_nonneg hm₀.le hu.le) hu'
  have hcoef : (133 / 1000) * n ^ 2 * n ≤ m * ((2 / 15) * m ^ 2 - 1 / 6) := by
    have hsq : (61 : ℝ) ^ 2 ≤ n ^ 2 := by gcongr
    have h : (133 / 1000) * n ^ 2 ≤ (2 / 15) * m ^ 2 - 1 / 6 := by
      have hnm : n ^ 2 ≤ m ^ 2 := by gcongr
      linarith
    calc
      _ ≤ ((2 / 15) * m ^ 2 - 1 / 6) * m :=
        mul_le_mul h hm hn₀.le ((by positivity : 0 ≤ (133 / 1000) * n ^ 2).trans h)
      _ = _ := mul_comm _ _
  apply (le_div_iff₀ hn₀).mpr
  have hupper := mul_le_mul_of_nonneg_left (Real.sin_le hu.le)
    (show 0 ≤ (133 / 1000) * n ^ 2 * u ^ 2 * n by positivity)
  have hprod := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ u ^ 3 by positivity)
  have he : (m - Real.sin (m * u) / Real.sin u) * Real.sin u =
      m * Real.sin u - Real.sin (m * u) := by
    rw [sub_mul, div_mul_cancel₀ _ hs.ne']
  apply (le_of_mul_le_mul_right ?_ hs)
  rw [he]
  nlinarith only [h₁, h₂, hupper, hprod]

private theorem betaOscillatoryK_neg_real {t u : ℝ} {k : ℕ} (hs : Real.sin u ≠ 0) :
    complexBetaOscillatoryK t k (-(u : ℂ)) =
      conj (complexBetaOscillatoryK t k (u : ℂ)) := by
  let r := complexBetaAngle (u : ℂ)
  let q := complexBetaAngle (-(u : ℂ))
  have hr : r.im ≠ 0 := by
    dsimp [r]
    rw [complexBetaAngle_real_im]
    exact neg_ne_zero.mpr hs
  have hrq : conj r = q := conj_complexBetaAngle u
  have hqr : conj q = r := by rw [← hrq, conj_conj]
  have hq : q.im ≠ 0 := by rw [← hrq, conj_im]; exact neg_ne_zero.mpr hr
  have hG (w : ℝ → ℝ) :=
    (betaGRadial_conj_of_im_ne_zero t k hq w).trans
      (congrArg (fun z => normalizedBetaGRadial t k z (fun s => (w s : ℂ))) hqr)
  have hH (w : ℝ → ℝ) :=
    (betaHRadial_conj_of_im_ne_zero t k hr w).trans
      (congrArg (fun z => normalizedBetaHRadial t k z (fun s => (w s : ℂ))) hrq)
  have hG₁ := hG (fun _ => 1)
  have hG₂ := hG (fun s => 1 - s)
  have hH₁ := hH (fun _ => 1)
  have hH₂ := hH (fun s => 1 - s)
  simp only [ofReal_one, ofReal_sub] at hG₁ hG₂ hH₁ hH₂
  simp only [complexBetaOscillatoryK, complexBetaOscillatoryH, neg_neg, map_sub, map_mul,
    map_add, map_one, conj_ofReal]
  change _ = conj (normalizedBetaHRadial t k r (fun _ => 1)) *
    (1 + (t : ℂ) * conj (normalizedBetaGRadial t k q (fun s => 1 - (s : ℂ)))) -
    conj (normalizedBetaHRadial t k r (fun s => 1 - (s : ℂ))) *
    (1 + (t : ℂ) * conj (normalizedBetaGRadial t k q (fun _ => 1)))
  rw [hG₁, hG₂, hH₁, hH₂]

private theorem betaOscillatoryL_neg_real {t u : ℝ} {k : ℕ}
    (hK₀ : (complexBetaOscillatoryK t k 0).im = 0) (hu : u ≠ 0) (hs : Real.sin u ≠ 0) :
    complexBetaOscillatoryL t k (-(u : ℂ)) =
      -conj (complexBetaOscillatoryL t k (u : ℂ)) := by
  have hK : conj (complexBetaOscillatoryK t k 0) = complexBetaOscillatoryK t k 0 := by
    apply Complex.ext <;> simp [hK₀]
  have hz := ofReal_ne_zero.mpr hu
  unfold complexBetaOscillatoryL
  rw [dslope_div_sin_eq_quotient _ (neg_ne_zero.mpr hz), dslope_div_sin_eq_quotient _ hz,
    Complex.sin_neg, betaOscillatoryK_neg_real hs, map_div₀, map_sub, hK, ← ofReal_sin,
    conj_ofReal, div_neg]

private theorem betaOscillatoryJ_even (t : ℝ) (k : ℕ) :
    Function.Even (complexBetaOscillatoryJ t k) := by
  intro z
  by_cases hz : z = 0
  · simp [hz]
  rw [betaOscillatoryJ_eq_quotient t k (neg_ne_zero.mpr hz), betaOscillatoryJ_eq_quotient t k hz,
    Complex.sin_neg, betaQuadraticNumerator, betaQuadraticNumerator, neg_neg, ← neg_sub,
    neg_div, neg_div_neg_eq]

private theorem abs_sub_le_sq_of_hasDerivAt {f f' f'' : ℝ → ℝ} {u B : ℝ} (hu : 0 ≤ u)
    (hf : ∀ v ∈ Icc 0 u, HasDerivAt f (f' v) v)
    (hf' : ∀ v ∈ Icc 0 u, HasDerivAt f' (f'' v) v)
    (hzero : f' 0 = 0) (hf'' : ∀ v ∈ Icc 0 u, |f'' v| ≤ B) :
    |f u - f 0| ≤ (B / 2) * u ^ 2 := by
  have hf'_abs (v : ℝ) (hv : v ∈ Icc 0 u) : |f' v| ≤ B * v := by
    have hsub : Icc 0 v ⊆ Icc 0 u := Icc_subset_Icc_right hv.2
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun w hw => (hf' w (hsub hw)).hasDerivWithinAt)
      (fun w hw => by simpa [Real.norm_eq_abs] using hf'' w (hsub (Ico_subset_Icc_self hw)))
      v (right_mem_Icc.mpr hv.1)
    simpa [hzero, Real.norm_eq_abs, abs_of_nonneg hv.1] using h
  have hmon (c : ℝ) (hc : |c| ≤ 1) :
      MonotoneOn (fun v => (B / 2) * v ^ 2 + c * f v) (Icc 0 u) := by
    have hd (v : ℝ) (hv : v ∈ Icc 0 u) :
        HasDerivAt (fun w => (B / 2) * w ^ 2 + c * f w) (B * v + c * f' v) v := by
      convert (((hasDerivAt_pow 2 v).const_mul (B / 2)).add ((hf v hv).const_mul c)) using 1
      ring
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
      (fun v hv => (hd v hv).continuousAt.continuousWithinAt)
      (fun v hv => (hd v (interior_subset hv)).hasDerivWithinAt)
    intro v hv
    have hprod : |c * f' v| ≤ B * v := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) hc).trans (hf'_abs v (interior_subset hv))
    linarith only [(abs_le.mp hprod).1]
  have hpos := hmon 1 (by norm_num) (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  have hneg := hmon (-1) (by norm_num) (left_mem_Icc.mpr hu) (right_mem_Icc.mpr hu) hu
  norm_num at hpos hneg
  exact abs_le.mpr ⟨by linarith only [hpos], by linarith only [hneg]⟩

private theorem abs_sub_le_sq_of_complex_deriv {F : ℂ → ℂ} {u B : ℝ}
    (hu : 0 ≤ u) (hmem : ∀ v ∈ Icc 0 u, (v : ℂ) ∈ Metric.ball (0 : ℂ) (Real.pi / 2))
    (hF : DifferentiableOn ℂ F (Metric.ball 0 (Real.pi / 2)))
    (P : ℂ →L[ℝ] ℝ) (hP : ∀ z : ℂ, |P z| ≤ ‖z‖)
    (heven : (fun v : ℝ => P (F (-(v : ℂ)))) =ᶠ[𝓝 0] fun v : ℝ => P (F (v : ℂ)))
    (hB : ∀ v ∈ Icc 0 u, ‖iteratedDeriv 2 F (v : ℂ)‖ ≤ B) :
    |P (F (u : ℂ)) - P (F 0)| ≤ (B / 2) * u ^ 2 := by
  have hd (v : ℝ) (hv : v ∈ Icc 0 u) :
      HasDerivAt (fun w : ℝ => P (F (w : ℂ))) (P (deriv F (v : ℂ))) v :=
    P.hasFDerivAt.comp_hasDerivAt _ ((hF.differentiableAt
      (Metric.isOpen_ball.mem_nhds (hmem v hv))).hasDerivAt.comp_ofReal)
  have hd' (v : ℝ) (hv : v ∈ Icc 0 u) :
      HasDerivAt (fun w : ℝ => P (deriv F (w : ℂ))) (P (iteratedDeriv 2 F (v : ℂ))) v := by
    have h := ((hF.deriv Metric.isOpen_ball).differentiableAt
      (Metric.isOpen_ball.mem_nhds (hmem v hv))).hasDerivAt.comp_ofReal
    simpa only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_zero,
      Function.comp_def] using P.hasFDerivAt.comp_hasDerivAt v h
  have hzero := hd 0 (left_mem_Icc.mpr hu)
  have hneg := (show HasDerivAt _ _ (-(0 : ℝ)) from by simpa only [neg_zero] using hzero).comp
    (0 : ℝ) (hasDerivAt_neg' 0)
  have hneg' : HasDerivAt (fun w : ℝ => P (F (w : ℂ))) (-(P (deriv F 0))) 0 := by
    apply HasDerivAt.congr_of_eventuallyEq _ heven.symm
    simpa only [Function.comp_def, ofReal_neg, ofReal_zero, mul_neg, mul_one] using hneg
  have h₀ : P (deriv F 0) = 0 := by
    have h := hzero.deriv
    rw [ofReal_zero, hneg'.deriv] at h
    linarith
  simpa only [ofReal_zero] using
    abs_sub_le_sq_of_hasDerivAt hu hd hd' (by simpa only [ofReal_zero] using h₀)
      (fun v hv => (hP _).trans (hB v hv))

private theorem norm_iteratedDeriv_phase_mul_le {F : ℂ → ℂ} {m v B : ℝ} (hm : 0 ≤ m)
    (hF : ContDiffAt ℂ 2 F (v : ℂ)) (h₀ : ‖F (v : ℂ)‖ ≤ B)
    (h₁ : ‖deriv F (v : ℂ)‖ ≤ 8) (h₂ : ‖iteratedDeriv 2 F (v : ℂ)‖ ≤ 22) :
    ‖iteratedDeriv 2 (fun z => complexBetaAngle ((m : ℂ) * z) * F z) (v : ℂ)‖ ≤
      B * m ^ 2 + 16 * m + 22 := by
  let c : ℂ := -(m : ℂ) * I
  let A (z : ℂ) := exp (c * z)
  have he (z : ℂ) : complexBetaAngle ((m : ℂ) * z) = A z := by
    unfold complexBetaAngle A c
    congr 1
    ring
  simp_rw [he]
  have hd (z : ℂ) : HasDerivAt A (c * A z) z := by
    have h := ((hasDerivAt_id z).const_mul c).cexp
    simpa only [A, id_eq, one_mul, mul_comm c] using h
  have hda : deriv A = fun z => c * A z := funext fun z => (hd z).deriv
  have hdd : iteratedDeriv 2 A (v : ℂ) = c * (c * A (v : ℂ)) := by
    rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one, hda]
    exact ((hd _).const_mul c).deriv
  have hc : ‖c‖ = m := by simp [c, norm_real, Real.norm_of_nonneg hm]
  have hA : ‖A (v : ℂ)‖ = 1 := by
    rw [← he, ← ofReal_mul, norm_complexBetaAngle_real]
  have hAd : ContDiffAt ℂ 2 A (v : ℂ) := by unfold A; fun_prop
  have hform := iteratedDeriv_fun_mul hAd hF
  norm_num [Finset.sum_range_succ, iteratedDeriv_one, hda, hdd] at hform
  rw [hform]
  refine (norm_add_le _ _).trans ?_
  have hfirst := norm_add_le
    (A (v : ℂ) * iteratedDeriv 2 F (v : ℂ))
    (2 * (c * A (v : ℂ)) * deriv F (v : ℂ))
  refine (add_le_add hfirst le_rfl).trans ?_
  simp only [norm_mul, hA, hc, norm_ofNat, mul_one, one_mul]
  calc
    _ ≤ 22 + 2 * m * 8 + m * m * B := by gcongr
    _ = _ := by ring

private theorem first_short_arc_gain {t u gain : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 59 ≤ k)
    (hu : 0 < u) (hu' : u ≤ 2 / ((k : ℝ) + 2 + t))
    (hgain₀ : gain ≤ (complexBetaOscillatoryK t k 0).re * (133 / 1000)) :
    let n : ℝ := (k : ℝ) + 2
    u ^ 2 * (gain * n ^ 2 - (8 / 5) * n - 5 / n ^ 3) ≤
      normalizedBetaOscillatory t k u - normalizedBetaOscillatoryAtZero t k := by
  let n : ℝ := (k : ℝ) + 2
  let m := n + t
  let A := (complexBetaOscillatoryK t k 0).re
  let a := t * betaRho t k
  let L := complexBetaOscillatoryL t k
  let J := complexBetaOscillatoryJ t k
  let F (z : ℂ) := complexBetaAngle ((m : ℂ) * z) * L z
  have hn : 61 ≤ n := by dsimp [n]; exact_mod_cast (show 61 ≤ k + 2 by omega)
  have hn₀ : 0 < n := by linarith
  have hm : 0 < m := by dsimp [m]; positivity
  have hm₁ : m ≤ n + 1 := by dsimp [m]; linarith
  have hu₁ : u < 1 := hu'.trans_lt ((div_lt_iff₀ hm).mpr (by dsimp [m]; linarith))
  have hs := Real.sin_pos_of_pos_of_lt_pi hu (by linarith [Real.pi_gt_three])
  have hK := oscillatoryK_zero_bounds ht ht₁ hk
  have hρ := (beta_normalizer_bounds t ht ht₁ k).2.2
  have ha : 0 ≤ a := mul_nonneg ht.le hρ.1.le
  have ha₁ : a ≤ 1 := (mul_le_of_le_one_right ht.le hρ.2.le).trans ht₁.le
  have hL := differentiableOn_dslope_div_sin
    (differentiableOn_betaOscillatoryK ht ht₁ (show 0 < k by omega))
  have hJ : DifferentiableOn ℂ J (Metric.ball 0 (Real.pi / 2)) :=
    differentiableOn_dslope_div_sin (differentiableOn_betaQuadraticNumerator ht ht₁ k)
  have hF : DifferentiableOn ℂ F (Metric.ball 0 (Real.pi / 2)) := by
    apply DifferentiableOn.mul _ hL
    unfold complexBetaAngle
    fun_prop
  have hnorm (v : ℝ) (hv : v ∈ Icc 0 u) : ‖(v : ℂ)‖ ≤ 1 := by
    rw [norm_real, Real.norm_of_nonneg hv.1]
    exact hv.2.trans hu₁.le
  have hmem (v : ℝ) (hv : v ∈ Icc 0 u) : (v : ℂ) ∈ Metric.ball (0 : ℂ) (Real.pi / 2) := by
    rw [Metric.mem_ball, dist_zero_right]
    exact (hnorm v hv).trans_lt (by linarith [Real.pi_gt_three])
  have hFeven : (fun v : ℝ => (F (-(v : ℂ))).im) =ᶠ[𝓝 0] fun v : ℝ => (F (v : ℂ)).im := by
    filter_upwards [Ioo_mem_nhds (show -Real.pi < 0 by linarith [Real.pi_pos])
      Real.pi_pos] with v hv
    by_cases hv₀ : v = 0
    · simp [hv₀]
    have hsv : Real.sin v ≠ 0 := fun h =>
      hv₀ ((Real.sin_eq_zero_iff_of_lt_of_lt hv.1 hv.2).mp h)
    have hphase : complexBetaAngle ((m : ℂ) * -(v : ℂ)) =
        conj (complexBetaAngle ((m : ℂ) * (v : ℂ))) := by
      rw [mul_neg, ← ofReal_mul, conj_complexBetaAngle]
    unfold F L
    rw [hphase, betaOscillatoryL_neg_real hK.1 hv₀ hsv, mul_neg, ← map_mul, neg_im, conj_im,
      neg_neg]
  have hF₂ (v : ℝ) (hv : v ∈ Icc 0 u) : ‖iteratedDeriv 2 F (v : ℂ)‖ ≤ (16 / 5) * n ^ 2 := by
    have hLat : ContDiffAt ℂ 2 L (v : ℂ) :=
      (hL.analyticOnNhd Metric.isOpen_ball _ (hmem v hv)).contDiffAt
    obtain ⟨h₁, h₂, _⟩ :=
      oscillatory_derivative_bounds ht ht₁ hk hv.1 (hv.2.trans (hu'.trans (by gcongr; norm_num)))
    have hdist : ‖L (v : ℂ) - L 0‖ ≤ 8 * v := by
      have hd (w : ℝ) (hw : w ∈ Icc 0 u) :
          HasDerivWithinAt (fun z : ℝ => L (z : ℂ)) (deriv L (w : ℂ)) (Icc 0 u) w :=
        ((hL.differentiableAt (Metric.isOpen_ball.mem_nhds (hmem w hw))).hasDerivAt.comp_ofReal).hasDerivWithinAt
      simpa using norm_image_sub_le_of_norm_deriv_le_segment' hd
        (fun w hw => (oscillatory_derivative_bounds ht ht₁ hk hw.1 (hw.2.le.trans (hu'.trans (by gcongr; norm_num)))).1) v hv
    have hm₆₁ : 61 ≤ m := by dsimp [m]; linarith
    have hvSmall : v ≤ 2 / 61 :=
      hv.2.trans (hu'.trans (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hm₆₁))
    have h₀ : ‖L (v : ℂ)‖ ≤ 11 / 4 := by
      have h := (norm_add_le (L (v : ℂ) - L 0) (L 0)).trans
        (add_le_add hdist (norm_oscillatoryL_zero_le ht ht₁ hk))
      rw [sub_add_cancel] at h
      linarith only [h, hvSmall]
    refine (norm_iteratedDeriv_phase_mul_le hm.le hLat h₀ h₁ h₂).trans ?_
    have hsq : m ^ 2 ≤ (n + 1) ^ 2 := by gcongr
    nlinarith only [hsq, hm₁, mul_nonneg (show 0 ≤ n - 61 by linarith) (show 0 ≤ n by linarith),
      hn]
  have hFdiff := abs_sub_le_sq_of_complex_deriv hu.le hmem hF imCLM abs_im_le_norm hFeven hF₂
  have hJdiff := abs_sub_le_sq_of_complex_deriv hu.le hmem hJ reCLM abs_re_le_norm
    (Filter.Eventually.of_forall fun v : ℝ =>
      congrArg Complex.re (betaOscillatoryJ_even t k (v : ℂ)))
    (fun v hv => (oscillatory_derivative_bounds ht ht₁ hk hv.1 (hv.2.trans (hu'.trans (by gcongr; norm_num)))).2.2)
  have hmain : gain * n ^ 2 * u ^ 2 ≤ A * ((m - Real.sin (m * u) / Real.sin u) / n) := by
    have hmu : m * u ≤ 2 := by rw [mul_comm]; exact (le_div_iff₀ hm).mp hu'
    have h := oscillatory_sine_gain hn (by dsimp [m]; linarith) hu hmu
    have hA : 0 ≤ A := (by norm_num : (0 : ℝ) ≤ 207 / 1000).trans hK.2.1.le
    calc
      _ ≤ A * ((133 / 1000) * n ^ 2 * u ^ 2) := by
        nlinarith only [mul_le_mul_of_nonneg_right hgain₀
          (mul_nonneg (sq_nonneg n) (sq_nonneg u))]
      _ ≤ _ := mul_le_mul_of_nonneg_left h hA
  have hF₀ : F 0 = L 0 := by simp [F, complexBetaAngle]
  have hF₁ : -(8 / 5) * n * u ^ 2 ≤ ((F (u : ℂ)).im - (L 0).im) / n := by
    apply (le_div_iff₀ hn₀).mpr
    have h : |(F (u : ℂ)).im - (L 0).im| ≤ ((16 / 5) * n ^ 2 / 2) * u ^ 2 := by
      simpa only [imCLM_apply, hF₀] using hFdiff
    convert (abs_le.mp h).1 using 1
    ring
  have hJ₁ : (a / n ^ 2) * ((J (u : ℂ)).re - (J 0).re) ≤ (5 / n ^ 3) * u ^ 2 := by
    have h : |(J (u : ℂ)).re - (J 0).re| ≤ (10 / n / 2) * u ^ 2 := by
      simpa only [reCLM_apply] using hJdiff
    calc
      _ ≤ (a / n ^ 2) * ((10 / n / 2) * u ^ 2) := by
        gcongr
        exact (abs_le.mp h).2
      _ ≤ (1 / n ^ 2) * ((10 / n / 2) * u ^ 2) := by gcongr
      _ = _ := by field_simp; ring
  rw [normalizedBetaOscillatory_eq_centered hK.1 hu.ne' hs.ne']
  dsimp only
  rw [ofReal_mul]
  change _ ≤ -A * ((Real.sin (m * u) / Real.sin u) / n) + (F (u : ℂ)).im / n -
      (a / n ^ 2) * (J (u : ℂ)).re -
    (-A * (m / n) + (L 0).im / n - (a / n ^ 2) * (J 0).re)
  rw [sub_div, mul_sub] at hmain
  rw [sub_div] at hF₁
  rw [mul_sub] at hJ₁
  linear_combination hmain + hF₁ + hJ₁

private theorem first_short_arc_gain_ge_113 {t u : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 111 ≤ k)
    (hu : 0 < u) (hu' : u ≤ 2 / ((k : ℝ) + 2 + t)) :
    let n : ℝ := (k : ℝ) + 2
    u ^ 2 * ((29 / 1000) * n ^ 2 - (13 / 4) * n - 5 / n ^ 3) ≤
      normalizedBetaOscillatory t k u - normalizedBetaOscillatoryAtZero t k := by
  have h := first_short_arc_gain ht ht₁ (by omega : 59 ≤ k) hu hu' (gain := 29 / 1000)
    (by linarith [(oscillatoryK_zero_bound ht ht₁ hk).2])
  exact (mul_le_mul_of_nonneg_left
    (by linarith [show 0 ≤ (k : ℝ) by positivity]) (sq_nonneg u)).trans h

private theorem second_short_arc_gain_ge_113 {t u : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 111 ≤ k)
    (hu : 2 / ((k : ℝ) + 2 + t) ≤ u) (hu' : u ≤ 73 / 100) :
    let n : ℝ := (k : ℝ) + 2
    91 / 800 - 12 / n - (5 / 2) / n ^ 3 ≤
      normalizedBetaOscillatory t k u - normalizedBetaOscillatoryAtZero t k := by
  have h := second_short_arc_gain ht ht₁ (by omega : 75 ≤ k) hu hu' (gain := 91 / 800)
    (by linarith [(oscillatoryK_zero_bound ht ht₁ hk).2])
  have herr : (169 / 20 : ℝ) / ((k : ℝ) + 2) ≤ 12 / ((k : ℝ) + 2) := by gcongr; norm_num
  exact (by linarith only [herr] : _ ≤ _).trans h

/-- The interior oscillatory term approaches its removable endpoint value. -/
theorem tendsto_normalizedBetaOscillatory_endpoint {t : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 129 ≤ k) :
    Tendsto (normalizedBetaOscillatory t k) (𝓝[≠] 0) (𝓝 (normalizedBetaOscillatoryAtZero t k)) := by
  exact oscillatory_endpoint_limit_of_degree ht ht₁ (by omega : 59 ≤ k)

/-- The oscillatory gain on the middle arc is larger than one tenth. -/
theorem normalizedBetaOscillatoryAtZero_lt_of_middle_arc {t u : ℝ} (ht : 0 < t) (ht₁ : t < 1)
    {k : ℕ} (hk : 129 ≤ k) (hu : 0 < u) (huπ : u < Real.pi) (hc : |Real.cos u| ≤ 3 / 4) :
    1 / 10 + normalizedBetaOscillatoryAtZero t k < normalizedBetaOscillatory t k u := by
  exact middle_arc_gain ht ht₁ (by omega : 111 ≤ k) hu huπ hc

/-- The gain on the second short arc in the normalization by `A^2 t ρ`. -/
theorem normalizedBetaOscillatory_sub_endpoint_ge_of_second_short_arc {t u : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 129 ≤ k)
    (hu : 2 / ((k : ℝ) + 2 + t) ≤ u) (hu' : u ≤ 73 / 100) :
    let n : ℝ := (k : ℝ) + 2
    49 / 500 - 12 / n - (5 / 2) / n ^ 3 ≤
      normalizedBetaOscillatory t k u - normalizedBetaOscillatoryAtZero t k := by
  refine le_trans ?_ (second_short_arc_gain_ge_113 ht ht₁ (by omega : 111 ≤ k) hu hu')
  linarith

/-- The quadratic gain on the first short arc in the normalization by `A^2 t ρ`. -/
theorem normalizedBetaOscillatory_sub_endpoint_ge_of_first_short_arc {t u : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) {k : ℕ} (hk : 129 ≤ k)
    (hu : 0 < u) (hu' : u ≤ 2 / ((k : ℝ) + 2 + t)) :
    let n : ℝ := (k : ℝ) + 2
    u ^ 2 * ((26 / 1000) * n ^ 2 - (13 / 4) * n - 5 / n ^ 3) ≤
      normalizedBetaOscillatory t k u - normalizedBetaOscillatoryAtZero t k := by
  refine (mul_le_mul_of_nonneg_left ?_ (sq_nonneg u)).trans
    (first_short_arc_gain_ge_113 ht ht₁ (by omega : 111 ≤ k) hu hu')
  nlinarith only [sq_nonneg ((k : ℝ) + 2)]

end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
