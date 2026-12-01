import D5.S3.CharacterSums.DirichletBetaJointWindowPeaks
import D5.S3.CharacterSums.DirichletBetaPrimeRamp
import D5.S3.Weil.Mertens.IntegratedExplicit.PrimeOnlyTailCorrection

/-! The literal prime ramp in the residue class one modulo four. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators Topology
open D5.S3.Arith.Robin.CompleteMertensPeak (Q U)
open D5.S3.CharacterSums.DirichletRampEndpoint (gChi)
open D5.S3.CharacterSums.DirichletRampPrimeTail (chiFour HChi HChi_ramp_tail_root_limit)
open D5.S3.CharacterSums.DirichletBetaPrimeRamp
  (c4 primeOnlyCenteredRamp primeOnlyCenteredRamp_sub_gChi_re)
open D5.S3.CharacterSums.DirichletBetaWindowPeaks
  (normalizedBeta betaUpperMass sharp_joint_G_normalizedBeta_peak)
open D5.S3.Weil.Mertens.CompleteChebyshevTailIdentity
  (normalized_error_integral complete_chebyshev_tail_identity)
open D5.S3.Weil.Mertens.WeightedPrimeLimit (chebyshev_error_kernel_integrable)
open D5.S3.Weil.Mertens.IntegratedExplicit.PrimeOnlyTailCorrection
  (primeTail prime_integrable tail_eq prime_power_window_correction)
open D5.S3.Weil.Mertens.IntegratedExplicit.RHSharpActualEnvelope (G)
open D5.S3.Weil.ZeroData.ActualReciprocalSquareBounds (firstLiMass)

namespace D5.S3.CharacterSums.DirichletBetaResidueOnePrimeRamp

local notation "β" => DirichletBetaGrowth.beta

/-- The total untwisted prime-power correction to the linear center. -/
def C0 : ℝ := ∫ u in Ioi (1 : ℝ), (Chebyshev.psi u - Chebyshev.theta u) / u ^ 2

/-- The separately centered prime ramp in the class one modulo four. -/
def P1 (x : ℝ) : ℝ :=
  (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p => p % 4 = 1),
    Real.log (p : ℝ) * (x / (p : ℝ) - 1)) - x * Real.log x / 2 +
    (1 + Real.eulerMascheroniConstant + C0 + Real.log 2 / 2 + (logDeriv β 1).re + c4) * x / 2

/-- The square-root normalization of the literal residue-class ramp in log time. -/
def normalizedP1 (t : ℝ) : ℝ := Real.exp (-t / 2) * P1 (Real.exp t)

private theorem primeRamp_eq_theta_integral {x : ℝ} (hx : 1 ≤ x) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) * (x / (p : ℝ) - 1)) =
      x * ∫ u in Ioc (1 : ℝ) x, Chebyshev.theta u / u ^ 2 := by
  let c : ℕ → ℝ := fun p => if p.Prime then Real.log (p : ℝ) else 0
  let f : ℝ → ℝ := fun u => u⁻¹ - x⁻¹
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hderiv (u : ℝ) (hu : u ∈ Icc (1 : ℝ) x) :
      HasDerivAt f (-(1 / u ^ 2)) u := by
    have hu0 : u ≠ 0 := (zero_lt_one.trans_le hu.1).ne'
    simpa only [f, one_div] using (hasDerivAt_inv hu0).sub_const (x⁻¹)
  have hcont : ContinuousOn (fun u : ℝ => -(1 / u ^ 2)) (Icc 1 x) :=
    (continuousOn_const.div (continuous_id.pow 2).continuousOn
      (fun _ hu => pow_ne_zero 2 (zero_lt_one.trans_le hu.1).ne')).neg
  have hdi : IntegrableOn (deriv f) (Icc 1 x) := by
    refine hcont.integrableOn_Icc.congr_fun ?_ measurableSet_Icc
    intro u hu
    exact (hderiv u hu).deriv.symm
  have hab := sum_mul_eq_sub_integral_mul₀ c (by simp [c]) x
    (fun u hu => (hderiv u hu).differentiableAt) hdi
  have hsum : (∑ p ∈ Finset.Icc 0 ⌊x⌋₊, f p * c p) =
      ∑ p ∈ Nat.primesLE ⌊x⌋₊, f p * Real.log (p : ℝ) := by
    simp only [c, mul_ite, mul_zero]
    rw [← Finset.sum_filter, Nat.primesLE_eq_filter_Icc_zero]
  have htheta (u : ℝ) : (∑ p ∈ Finset.Icc 0 ⌊u⌋₊, c p) = Chebyshev.theta u := by
    simp only [c, ← Finset.sum_filter, Chebyshev.theta_eq_sum_Icc]
  have hprod :
      (∫ u in Ioc (1 : ℝ) x, deriv f u * ∑ p ∈ Finset.Icc 0 ⌊u⌋₊, c p) =
        -(∫ u in Ioc (1 : ℝ) x, Chebyshev.theta u / u ^ 2) := by
    rw [← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioc ?_
    intro u hu
    change deriv f u * (∑ p ∈ Finset.Icc 0 ⌊u⌋₊, c p) = -(Chebyshev.theta u / u ^ 2)
    rw [htheta u, (hderiv u ⟨hu.1.le, hu.2⟩).deriv]
    ring
  rw [hsum, hprod, show f x = 0 by simp [f], zero_mul, zero_sub, neg_neg] at hab
  rw [← hab, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  calc
    _ = (x * (p : ℝ)⁻¹ - x * x⁻¹) * Real.log (p : ℝ) := by
      rw [mul_inv_cancel₀ hx0.ne', div_eq_mul_inv]
      ring
    _ = _ := by dsimp [f]; ring

/-- The centered literal untwisted prime ramp is the negative Chebyshev prime tail
multiplied by the cutoff. -/
theorem untwisted_prime_ramp_eq_neg_mul_primeTail {x : ℝ} (hx : 1 ≤ x) :
    (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) * (x / (p : ℝ) - 1)) -
      x * Real.log x + (1 + Real.eulerMascheroniConstant + C0) * x = -x * primeTail x := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have htotalPsi : Q 1 = -1 - Real.eulerMascheroniConstant :=
    normalized_error_integral chebyshev_error_kernel_integrable
  have hdiff : Q 1 - primeTail 1 = C0 := tail_eq (x := 1) le_rfl
  have htotal : primeTail 1 = -1 - Real.eulerMascheroniConstant - C0 := by
    linarith only [htotalPsi, hdiff]
  have hsplit :
      (∫ u in Ioc (1 : ℝ) x, (Chebyshev.theta u - u) / u ^ 2) + primeTail x =
        primeTail 1 := by
    simpa only [primeTail, intervalIntegral.integral_of_le hx] using
      intervalIntegral.integral_interval_add_Ioi prime_integrable
        (prime_integrable.mono_set (Ioi_subset_Ioi hx))
  have hinv : ContinuousOn (fun u : ℝ => u⁻¹) (Icc 1 x) :=
    continuousOn_id.inv₀ (fun _ hu => (zero_lt_one.trans_le hu.1).ne')
  have hlogi : IntegrableOn (fun u : ℝ => u⁻¹) (Ioc 1 x) :=
    hinv.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hlogv : (∫ u in Ioc (1 : ℝ) x, u⁻¹) = Real.log x := by
    rw [← intervalIntegral.integral_of_le hx, integral_inv_of_pos one_pos hx0, div_one]
  have hfinite :
      (∫ u in Ioc (1 : ℝ) x, (Chebyshev.theta u - u) / u ^ 2) =
        -1 - Real.eulerMascheroniConstant - C0 - primeTail x := by
    linarith only [hsplit, htotal]
  have htheta :
      (∫ u in Ioc (1 : ℝ) x, Chebyshev.theta u / u ^ 2) =
        (∫ u in Ioc (1 : ℝ) x, (Chebyshev.theta u - u) / u ^ 2) + Real.log x := by
    calc
      _ = ∫ u in Ioc (1 : ℝ) x, (Chebyshev.theta u - u) / u ^ 2 + u⁻¹ := by
        refine setIntegral_congr_fun measurableSet_Ioc ?_
        intro u hu
        field_simp [(zero_lt_one.trans hu.1).ne']; ring
      _ = _ := by rw [integral_add (prime_integrable.mono_set Ioc_subset_Ioi_self) hlogi, hlogv]
  rw [primeRamp_eq_theta_integral hx, htheta, hfinite]
  ring

private theorem residueOne_indicator {p : ℕ} (hp : p.Prime) :
    (if p % 4 = 1 then (2 : ℝ) else 0) = 1 + chiFour p - (if p = 2 then 1 else 0) := by
  by_cases hp2 : p = 2
  · subst p
    rw [chiFour, ZMod.χ₄_nat_eq_if_mod_four]
    norm_num
  · have hmod : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    rw [chiFour, ZMod.χ₄_nat_eq_if_mod_four]
    by_cases h : p % 4 = 1 <;> norm_num [h, hmod, hp2]

private theorem twice_residueOne_sum {x : ℝ} (hx : 2 ≤ x) :
    2 * (∑ p ∈ (Nat.primesLE ⌊x⌋₊).filter (fun p => p % 4 = 1),
      Real.log (p : ℝ) * (x / (p : ℝ) - 1)) =
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, Real.log (p : ℝ) * (x / (p : ℝ) - 1)) +
      (∑ p ∈ Nat.primesLE ⌊x⌋₊, chiFour p * Real.log (p : ℝ) * (x / (p : ℝ) - 1)) -
      Real.log 2 * (x / 2 - 1) := by
  let s := Nat.primesLE ⌊x⌋₊
  let w (p : ℕ) := Real.log (p : ℝ) * (x / (p : ℝ) - 1)
  have htwo : 2 ∈ s := Nat.mem_primesLE.mpr ⟨Nat.le_floor hx, Nat.prime_two⟩
  have htwoTerm : (∑ p ∈ s, if p = 2 then w p else 0) = w 2 := by
    simp only [Finset.sum_ite_eq', ite_eq_left htwo]
  change 2 * (∑ p ∈ s.filter (fun p => p % 4 = 1), w p) =
    (∑ p ∈ s, w p) +
    (∑ p ∈ s, chiFour p * Real.log (p : ℝ) * (x / (p : ℝ) - 1)) - w 2
  rw [← htwoTerm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
    Finset.sum_filter, Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' : p.Prime := (Nat.mem_primesLE.mp hp).2
  calc
    _ = (if p % 4 = 1 then (2 : ℝ) else 0) * w p := by split_ifs <;> ring
    _ = _ := by
      rw [residueOne_indicator hp']
      dsimp [w]
      split_ifs <;> ring

/-- At every real cutoff at least two, removing the prime two leaves an exact
constant after its linear contribution has been included in the center. -/
theorem P1_eq_primeTail_add_primeOnlyCenteredRamp {x : ℝ} (hx : 2 ≤ x) :
    P1 x = (-x * primeTail x + Real.log 2 + primeOnlyCenteredRamp x) / 2 := by
  have hresidue := twice_residueOne_sum hx
  have hx1 : (1 : ℝ) ≤ x := (by norm_num : (1 : ℝ) ≤ 2).trans hx
  have huntwisted := untwisted_prime_ramp_eq_neg_mul_primeTail hx1
  unfold P1 primeOnlyCenteredRamp
  linear_combination hresidue / 2 + huntwisted / 2

/-- The two PNT square corrections each contribute two before taking their mean.
The prime-two constant decays under square-root normalization. -/
theorem normalizedP1_sub_joint_tendsto :
    Tendsto (fun t : ℝ => normalizedP1 t - (G t + normalizedBeta t) / 2) atTop (𝓝 2) := by
  have hzeta := prime_power_window_correction.1.comp Real.tendsto_exp_atTop
  have hbeta := HChi_ramp_tail_root_limit.comp Real.tendsto_exp_atTop
  have hdecay : Tendsto (fun t : ℝ => Real.exp (-t / 2)) atTop (𝓝 0) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.atTop_mul_const (by norm_num : (0 : ℝ) < 1 / 2))).congr
        (fun t => by simp [div_eq_mul_inv, neg_mul])
  have hcorrections : Tendsto (fun t : ℝ =>
      (Real.sqrt (Real.exp t) * (Q (Real.exp t) - primeTail (Real.exp t)) +
        Real.exp t * (∫ u in Ioi (Real.exp t), HChi u / u ^ 2) / Real.sqrt (Real.exp t) +
        Real.exp (-t / 2) * Real.log 2) / 2) atTop (𝓝 2) := by
    simpa only [Function.comp_def, zero_mul, add_zero, show (2 : ℝ) + 2 = 4 by norm_num,
      show (4 : ℝ) / 2 = 2 by norm_num] using
      ((hzeta.add hbeta).add (hdecay.mul_const (Real.log 2))).div_const 2
  apply hcorrections.congr'
  filter_upwards [eventually_ge_atTop (Real.log 2)] with t ht
  have hx : (2 : ℝ) ≤ Real.exp t := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 2)]
    exact Real.exp_le_exp.mpr ht
  have hx1 : (1 : ℝ) ≤ Real.exp t := (by norm_num : (1 : ℝ) ≤ 2).trans hx
  have hQ := complete_chebyshev_tail_identity chebyshev_error_kernel_integrable hx
  change Q (Real.exp t) = _ at hQ
  have hU : U (Real.exp t) = -Q (Real.exp t) * Real.exp t := by
    rw [hQ, U]
    field_simp [(Real.exp_pos t).ne']; ring
  have hscale : Real.exp (-t / 2) * Real.exp t = Real.sqrt (Real.exp t) := by
    rw [← Real.exp_add, ← Real.exp_half]
    congr 1
    ring
  have hinv : Real.exp (-t / 2) = (Real.sqrt (Real.exp t))⁻¹ := by
    rw [show -t / 2 = -(t / 2) by ring, Real.exp_neg, Real.exp_half]
  symm
  rw [normalizedP1, P1_eq_primeTail_add_primeOnlyCenteredRamp hx, G, normalizedBeta, hU]
  calc
    _ = (Real.exp (-t / 2) * Real.exp t * (Q (Real.exp t) - primeTail (Real.exp t)) +
        Real.exp (-t / 2) * (primeOnlyCenteredRamp (Real.exp t) -
          (gChi DirichletBetaGrowth.character (Real.exp t)).re) +
        Real.exp (-t / 2) * Real.log 2) / 2 := by ring
    _ = _ := by
      rw [hscale, primeOnlyCenteredRamp_sub_gChi_re hx1, hinv]
      ring

/-- The sharp upper peak of the literal residue-one prime ramp in late log windows. -/
theorem sharp_normalizedP1_peak (rh : RiemannHypothesis)
    (hline : ∀ z : ℂ, β z = 0 → 0 < z.re → z.re < 1 → z.re = 1 / 2)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ L T₀ : ℝ, 0 < L ∧ 0 ≤ T₀ ∧
      (∀ t : ℝ, T₀ ≤ t → normalizedP1 t < 2 + (firstLiMass + betaUpperMass) / 2 + ε) ∧
      (∀ T B : ℝ, T₀ ≤ T → L ≤ B → ∃ j : ℕ, (j : ℝ) ∈ Icc T (T + B) ∧
        |normalizedP1 (j : ℝ) - (2 + (firstLiMass + betaUpperMass) / 2)| < ε) := by
  obtain ⟨L, R, hL, hR, hUpper, hPeak⟩ := sharp_joint_G_normalizedBeta_peak rh hline (half_pos hε)
  obtain ⟨S, hS⟩ := eventually_atTop.mp
    ((Metric.tendsto_nhds.mp normalizedP1_sub_joint_tendsto) (ε / 2) (half_pos hε))
  refine ⟨L, max R S, hL, hR.trans (le_max_left _ _), ?_, ?_⟩
  · intro t ht
    have hMean := hUpper t ((le_max_left R S).trans ht)
    have hCorrection := hS t ((le_max_right R S).trans ht)
    rw [Real.dist_eq, abs_lt] at hCorrection
    linarith only [hMean, hCorrection.2]
  · intro T B hT hB
    obtain ⟨j, hj, _, _, hMean⟩ := hPeak T B ((le_max_left R S).trans hT) hB
    have hCorrection := hS (j : ℝ) ((le_max_right R S).trans (hT.trans hj.1))
    rw [Real.dist_eq] at hCorrection
    refine ⟨j, hj, ?_⟩
    calc
      _ = |(normalizedP1 (j : ℝ) - (G (j : ℝ) + normalizedBeta (j : ℝ)) / 2 - 2) +
          ((G (j : ℝ) + normalizedBeta (j : ℝ)) / 2 -
            (firstLiMass + betaUpperMass) / 2)| := by
        congr 1
        ring
      _ ≤ |normalizedP1 (j : ℝ) - (G (j : ℝ) + normalizedBeta (j : ℝ)) / 2 - 2| +
          |(G (j : ℝ) + normalizedBeta (j : ℝ)) / 2 -
            (firstLiMass + betaUpperMass) / 2| := abs_add_le _ _
      _ < ε := by linarith only [hCorrection, hMean]

end D5.S3.CharacterSums.DirichletBetaResidueOnePrimeRamp
