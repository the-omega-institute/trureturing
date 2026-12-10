/- GID: D5/S3/Geometry/Riemannian/SphericalHeightTwoCycleRate
   generality: G
   mirror-B: D5/B/S3/Geometry/Riemannian/SphericalHeightTwoCycleRate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.Taylor]
   utility: none
   digest: Signed radial convergence rates at the spherical height two-cycle. -/

import D5.S3.Geometry.Riemannian.SphericalHeightBasin
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The multiplier and the quadratic coefficient at the frozen critical latitude. -/

open Filter Real Set
open scoped Topology

namespace D5.S3.Geometry.Riemannian.SphericalHeightTwoCycleRate

open SphericalHeightBasin SphericalHeightRetraction

noncomputable section

private def scaledCosine (η : ℝ) : ℝ := (1 + √(1 + 2 * η ^ 2)) / 2

private def multiplier (η : ℝ) : ℝ := scaledCosine η / (scaledCosine η - 1) ^ 2 - 1

private def zeroMultiplierStep : ℝ := √(4 + 2 * √5)

private def goldenRatio : ℝ := (1 + √5) / 2

private def quadraticCoefficient : ℝ := √goldenRatio * (1 + 1 / (2 * goldenRatio ^ 2))

private theorem scaledCosine_gt_two {η : ℝ} (hη : 2 < η) : 2 < scaledCosine η := by
  have hsq : (3 : ℝ) ^ 2 < 1 + 2 * η ^ 2 := by nlinarith
  have h := Real.sqrt_lt_sqrt (by norm_num) hsq
  rw [Real.sqrt_sq (by norm_num : 0 ≤ (3 : ℝ))] at h
  unfold scaledCosine
  linarith

private theorem step_sq (η : ℝ) : η ^ 2 = 2 * scaledCosine η * (scaledCosine η - 1) := by
  unfold scaledCosine
  nlinarith [Real.sq_sqrt (show 0 ≤ 1 + 2 * η ^ 2 by positivity)]

private theorem criticalRadius_trig {η : ℝ} (hη : 2 < η) :
    0 < criticalRadius η ∧ criticalRadius η < π / 2 ∧
    η * cos (criticalRadius η) = scaledCosine η ∧
    1 + (η * sin (criticalRadius η)) ^ 2 = (scaledCosine η - 1) ^ 2 := by
  let s := scaledCosine η
  have hs : 2 < s := scaledCosine_gt_two hη
  have hηpos : 0 < η := by linarith
  have hsη : s < η := by
    by_contra! h
    have hsq := mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ s + η by linarith)
    nlinarith [step_sq η]
  have hq : criticalRadius η = arccos (s / η) := by
    unfold criticalRadius criticalHeight
    congr 1
    dsimp [s, scaledCosine]
    ring
  have hratio : 0 < s / η := by positivity
  have hratio' : s / η < 1 := (div_lt_one hηpos).2 hsη
  have hc : η * cos (criticalRadius η) = s := by
    rw [hq, cos_arccos (by linarith) hratio'.le, mul_div_cancel₀ _ hηpos.ne']
  refine ⟨hq ▸ arccos_pos.mpr hratio', hq ▸ arccos_lt_pi_div_two.mpr hratio, hc, ?_⟩
  have htrig := congrArg (fun z : ℝ => η ^ 2 * z) (sin_sq_add_cos_sq (criticalRadius η))
  have hcos := congrArg (fun z : ℝ => z ^ 2) hc
  nlinarith [step_sq η]

private theorem turning_at_critical {η : ℝ} (hη : 2 < η) :
    turning η (criticalRadius η) = 2 * criticalRadius η := by
  let q := criticalRadius η
  let s := scaledCosine η
  obtain ⟨hq, hq', hcos, hsin⟩ := criticalRadius_trig hη
  have hs : 2 < s := scaledCosine_gt_two hη
  have hηpos : 0 < η := by linarith
  have hs₁ : 0 < s - 1 := by linarith
  have hcosA : cos (turning η q) = 1 / (s - 1) := by
    rw [turning, cos_arctan, hsin, Real.sqrt_sq hs₁.le]
  have hcosq : cos (2 * q) = 1 / (s - 1) := by
    have hc : cos q = s / η := (eq_div_iff hηpos.ne').2 (by simpa [mul_comm] using hcos)
    rw [cos_two_mul, hc]
    field_simp [hηpos.ne', hs₁.ne']
    linear_combination -s * step_sq η
  apply strictAntiOn_cos.injOn
  · exact ⟨arctan_nonneg.mpr (mul_nonneg hηpos.le
      (sin_nonneg_of_nonneg_of_le_pi hq.le (by linarith [pi_pos]))),
      (arctan_lt_pi_div_two _).le.trans (by linarith [pi_pos])⟩
  · change 2 * q ∈ Icc 0 π
    exact ⟨by linarith, by linarith⟩
  · exact hcosA.trans hcosq.symm

private theorem eventually_radialStep_eq {η : ℝ} (hη : 2 < η) :
    radialStep η =ᶠ[𝓝 (criticalRadius η)] fun r => turning η r - r := by
  have hcont : Continuous (fun r => turning η r - r) :=
    (continuous_arctan.comp (continuous_const.mul continuous_sin)).sub continuous_id
  have hpos : 0 < turning η (criticalRadius η) - criticalRadius η := by
    rw [turning_at_critical hη]
    linarith [(criticalRadius_trig hη).1]
  filter_upwards [hcont.continuousAt.eventually (eventually_gt_nhds hpos)] with r hr
  change 0 < turning η r - r at hr
  exact (abs_of_neg (by linarith : r - turning η r < 0)).trans (neg_sub _ _)

private theorem hasDerivAt_turning (η r : ℝ) :
    HasDerivAt (turning η) (η * cos r / (1 + (η * sin r) ^ 2)) r := by
  change HasDerivAt (fun x => arctan (η * sin x)) _ r
  simpa only [div_eq_mul_inv, one_mul, mul_comm] using ((hasDerivAt_sin r).const_mul η).arctan

private theorem hasDerivAt_radialStep {η : ℝ} (hη : 2 < η) :
    HasDerivAt (radialStep η) (multiplier η) (criticalRadius η) := by
  obtain ⟨_, _, hc, hs⟩ := criticalRadius_trig hη
  have h := (hasDerivAt_turning η (criticalRadius η)).sub (hasDerivAt_id _)
  rw [hc, hs] at h
  exact h.congr_of_eventuallyEq (eventually_radialStep_eq hη)

private theorem multiplier_bounds {η : ℝ} (hη : 2 < η) :
    -1 < multiplier η ∧ multiplier η < 1 := by
  let s := scaledCosine η
  have hs : 2 < s := scaledCosine_gt_two hη
  have hden : 0 < (s - 1) ^ 2 := pow_pos (by linarith) _
  have hl : 0 < s / (s - 1) ^ 2 := div_pos (by linarith) hden
  have hu : s / (s - 1) ^ 2 < 2 := (div_lt_iff₀ hden).2 (by
    nlinarith [mul_pos (show 0 < s - 2 by linarith) (show 0 < 2 * s - 1 by linarith)])
  change -1 < s / (s - 1) ^ 2 - 1 ∧ s / (s - 1) ^ 2 - 1 < 1
  constructor <;> linarith

private theorem multiplier_strictAnti : StrictAntiOn multiplier (Ioi 2) := by
  intro a ha b hb hab
  let s := scaledCosine a
  let t := scaledCosine b
  have hs : 2 < s := scaledCosine_gt_two ha
  have ht : 2 < t := scaledCosine_gt_two hb
  have hst : s < t := by
    have hsq : 1 + 2 * a ^ 2 < 1 + 2 * b ^ 2 := by
      have ha' : 2 < a := ha
      have hb' : 2 < b := hb
      nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < a + b by linarith)]
    have h := Real.sqrt_lt_sqrt (by positivity) hsq
    dsimp [s, t, scaledCosine]
    linarith
  change t / (t - 1) ^ 2 - 1 < s / (s - 1) ^ 2 - 1
  apply sub_lt_sub_right
  rw [div_lt_div_iff₀ (pow_pos (by linarith : 0 < t - 1) _)
    (pow_pos (by linarith : 0 < s - 1) _)]
  have hprod : 0 < s * t - 1 := by
    nlinarith [mul_pos (show 0 < s - 1 by linarith) (show 0 < t - 1 by linarith)]
  nlinarith [mul_pos (sub_pos.mpr hst) hprod]

private theorem goldenRatio_data : 1 < goldenRatio ∧ goldenRatio ^ 2 = goldenRatio + 1 := by
  have hs : (1 : ℝ) < √5 := by
    simpa using Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (1 : ℝ) < 5)
  unfold goldenRatio
  exact ⟨by linarith, by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]⟩

private theorem zeroMultiplierStep_gt_two : 2 < zeroMultiplierStep := by
  have hs : (2 : ℝ) ^ 2 < 4 + 2 * √5 := by
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 5)]
  simpa [zeroMultiplierStep, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] using
    Real.sqrt_lt_sqrt (by positivity : (0 : ℝ) ≤ 2 ^ 2) hs

private theorem scaledCosine_at_zeroMultiplierStep :
    scaledCosine zeroMultiplierStep = goldenRatio ^ 2 := by
  have hηsq : zeroMultiplierStep ^ 2 = 4 + 2 * √5 := Real.sq_sqrt (by positivity)
  have hrad : 1 + 2 * zeroMultiplierStep ^ 2 = (2 + √5) ^ 2 := by
    rw [hηsq]
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  rw [scaledCosine, hrad, Real.sqrt_sq (by positivity), goldenRatio_data.2]
  unfold goldenRatio
  ring

private theorem multiplier_zero : multiplier zeroMultiplierStep = 0 := by
  have hφ := goldenRatio_data
  unfold multiplier
  rw [scaledCosine_at_zeroMultiplierStep, show goldenRatio ^ 2 - 1 = goldenRatio by linarith [hφ.2]]
  rw [div_self (pow_ne_zero _ (by linarith [hφ.1])), sub_self]

private theorem multiplier_eq_zero_iff {η : ℝ} (hη : 2 < η) :
    multiplier η = 0 ↔ η = zeroMultiplierStep := by
  rw [← multiplier_zero, multiplier_strictAnti.injOn.eq_iff hη zeroMultiplierStep_gt_two]

private theorem hasDerivAt_deriv_turning (η r : ℝ) :
    HasDerivAt (deriv (turning η))
      (-(η * sin r) * (1 + (η * sin r) ^ 2 + 2 * (η * cos r) ^ 2) /
        (1 + (η * sin r) ^ 2) ^ 2) r := by
  have hEq : deriv (turning η) = (fun z => η * cos z / (1 + (η * sin z) ^ 2)) :=
    funext fun z => (hasDerivAt_turning η z).deriv
  rw [hEq]
  have hn := (hasDerivAt_cos r).const_mul η
  have hd := (((hasDerivAt_sin r).const_mul η).pow 2).const_add 1
  have h := hn.div hd (by positivity : 1 + (η * sin r) ^ 2 ≠ 0)
  convert h using 1
  simp only [Pi.pow_apply, Nat.reduceSub, pow_one, Nat.cast_ofNat]
  ring

private theorem quadratic_data :
    let η := zeroMultiplierStep
    let q := criticalRadius η
    iteratedDeriv 2 (fun r => turning η r - r) q = -2 * quadraticCoefficient := by
  dsimp only
  let η := zeroMultiplierStep
  let q := criticalRadius η
  let φ := goldenRatio
  have hφ : 1 < φ := goldenRatio_data.1
  have hφsq : φ ^ 2 = φ + 1 := goldenRatio_data.2
  have hη : 2 < η := zeroMultiplierStep_gt_two
  obtain ⟨hq, hq', hc, hd⟩ := criticalRadius_trig hη
  rw [scaledCosine_at_zeroMultiplierStep] at hc hd
  change η * cos q = φ ^ 2 at hc
  change 1 + (η * sin q) ^ 2 = (φ ^ 2 - 1) ^ 2 at hd
  rw [show φ ^ 2 - 1 = φ by linarith] at hd
  have hsin : η * sin q = √φ := by
    have hpos : 0 < η * sin q :=
      mul_pos (by linarith) (sin_pos_of_pos_of_lt_pi hq (by linarith [pi_pos]))
    rw [← Real.sqrt_sq hpos.le]
    congr 1
    linarith
  have hfirst : deriv (fun r => turning η r - r) = fun r => deriv (turning η) r - 1 := by
    funext r
    have h := (hasDerivAt_turning η r).sub (hasDerivAt_id r)
    exact h.deriv.trans (by rw [(hasDerivAt_turning η r).deriv])
  change iteratedDeriv 2 (fun r => turning η r - r) q = _
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, hfirst,
    ((hasDerivAt_deriv_turning η q).sub_const 1).deriv, hd, hc, hsin]
  change -(√φ) * (φ ^ 2 + 2 * (φ ^ 2) ^ 2) / (φ ^ 2) ^ 2 =
    -2 * (√φ * (1 + 1 / (2 * φ ^ 2)))
  field_simp [show φ ≠ 0 by linarith]
  ring

private theorem tendsto_signed_ratio {η : ℝ} (hη : 2 < η) :
    Tendsto (fun r => (radialStep η r - criticalRadius η) / (r - criticalRadius η))
      (𝓝[≠] (criticalRadius η)) (𝓝 (multiplier η)) := by
  have hfix : radialStep η (criticalRadius η) = criticalRadius η := by
    rw [(eventually_radialStep_eq hη).eq_of_nhds, turning_at_critical hη]
    ring
  have h := hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_radialStep hη)
  change Tendsto (fun r => slope (radialStep η) (criticalRadius η) r)
    (𝓝[≠] (criticalRadius η)) (𝓝 (multiplier η)) at h
  simpa only [slope_def_field, hfix] using h

/-- At the unique zero of the multiplier, the first nonzero radial term is quadratic. -/
private theorem tendsto_quadratic_ratio :
    let η := zeroMultiplierStep
    let q := criticalRadius η
    0 < quadraticCoefficient ∧
      Tendsto (fun r => (radialStep η r - q) / (r - q) ^ 2)
        (𝓝[≠] q) (𝓝 (-quadraticCoefficient)) := by
  dsimp only
  have hφ : 0 < goldenRatio := by linarith [goldenRatio_data.1]
  refine ⟨by unfold quadraticCoefficient; positivity, ?_⟩
  let η := zeroMultiplierStep
  let q := criticalRadius η
  let f := fun r => turning η r - r
  have hη : 2 < η := zeroMultiplierStep_gt_two
  have h₀ : f q = q := by
    dsimp [f, q]
    rw [turning_at_critical hη]
    ring
  have h₁ : deriv f q = 0 := by
    have h := (hasDerivAt_turning η q).sub (hasDerivAt_id q)
    obtain ⟨_, _, hc, hd⟩ := criticalRadius_trig hη
    rw [show η * cos q = scaledCosine η from hc,
      show 1 + (η * sin q) ^ 2 = (scaledCosine η - 1) ^ 2 from hd] at h
    exact h.deriv.trans multiplier_zero
  have h₂ : iteratedDeriv 2 f q = -2 * quadraticCoefficient := quadratic_data
  have hf : ContDiff ℝ 2 f := by
    exact (contDiff_arctan.comp (contDiff_const.mul contDiff_sin)).sub contDiff_id
  have ht := Real.taylor_tendsto (x₀ := q) convex_univ (mem_univ q) hf.contDiffOn
  rw [nhdsWithin_univ] at ht
  have hp (r : ℝ) : taylorWithinEval f 2 univ q r =
      q - quadraticCoefficient * (r - q) ^ 2 := by
    rw [show (2 : ℕ) = (0 + 1) + 1 by rfl, taylorWithinEval_succ, taylorWithinEval_succ,
      taylor_within_zero_eval, iteratedDerivWithin_univ, iteratedDerivWithin_univ]
    rw [iteratedDeriv_one, h₀, h₁, h₂]
    norm_num [smul_eq_mul]
    ring
  have hlim := (ht.mono_left (nhdsWithin_le_nhds (s := {q}ᶜ))).sub
    (tendsto_const_nhds (x := quadraticCoefficient))
  apply (show Tendsto _ (𝓝[≠] q) (𝓝 (-quadraticCoefficient)) from by simpa only [zero_sub] using hlim).congr'
  filter_upwards [(eventually_radialStep_eq hη).filter_mono
    (nhdsWithin_le_nhds (s := {q}ᶜ)), self_mem_nhdsWithin] with r hr hne
  change (f r - taylorWithinEval f 2 univ q r) / (r - q) ^ 2 - quadraticCoefficient =
    (radialStep η r - q) / (r - q) ^ 2
  rw [hp, hr]
  change (f r - (q - quadraticCoefficient * (r - q) ^ 2)) / (r - q) ^ 2 -
    quadraticCoefficient = (f r - q) / (r - q) ^ 2
  have hrq : r - q ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hrq]
  ring

section Orbit

open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem cos_radius {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1) :
    cos (radius p x) = -⟪p, x⟫_ℝ := by
  have h := abs_le.mp (show |⟪p, x⟫_ℝ| ≤ 1 by simpa [hp, hx] using abs_real_inner_le_norm p x)
  exact cos_arccos (by linarith [h.2]) (by linarith [h.1])

private theorem radius_step_of_reverses {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    {η : ℝ} (hreverses : radius p x ≤ turning η (radius p x)) :
    radius p (step p η x) = turning η (radius p x) - radius p x := by
  let r := radius p x
  have hr : 0 ≤ r := arccos_nonneg _
  have hlt : turning η r < π / 2 := arctan_lt_pi_div_two _
  have hs := (step_geometry (p := p) hx η).2.2
  have hcx : ⟪p, x⟫_ℝ = -cos r := by rw [cos_radius hp hx, neg_neg]
  have hsin : 1 - cos r ^ 2 = sin r ^ 2 := by linarith [sin_sq_add_cos_sq r]
  have hheight := hs.2.1
  rw [hcx, hp, one_pow, neg_sq, hsin] at hheight
  have hcos : cos (turning η r - r) = -⟪p, step p η x⟫_ℝ := by
    rw [hheight, cos_sub, turning, cos_arctan, sin_arctan, ← mul_pow]
    ring
  change arccos (-⟪p, step p η x⟫_ℝ) = turning η r - r
  rw [← hcos, arccos_cos (sub_nonneg.mpr hreverses) (by linarith [pi_pos])]

private theorem orbit_unit {p x : E} (hx : ‖x‖ = 1) (η : ℝ) (n : ℕ) :
    ‖(step p η)^[n] x‖ = 1 := by
  induction n with
  | zero => exact hx
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact (step_geometry (p := p) ih η).2.2.1

private theorem orbit_rate {p x : E} (hp : ‖p‖ = 1) (hx : ‖x‖ = 1)
    (hn : x ≠ p) {η : ℝ} (hη : 2 < η) (hbasin : ∀ k, radius p x ≠ arrivalRadius η k) :
    let a := fun n : ℕ => radius p ((step p η)^[n] x)
    let q := criticalRadius η
    (∃ N, (step p η)^[N + 1] x ≠ (step p η)^[N] x ∧
      (step p η)^[N + 2] x = (step p η)^[N] x ∧ ∀ n, a (N + n) = q) ∨
    ((∀ n, a n ≠ q) ∧
      Tendsto (fun n => (a (n + 1) - q) / (a n - q)) atTop (𝓝 (multiplier η)) ∧
      (η = zeroMultiplierStep →
        Tendsto (fun n => (a (n + 1) - q) / (a n - q) ^ 2) atTop
          (𝓝 (-quadraticCoefficient)))) := by
  let a := fun n : ℕ => radius p ((step p η)^[n] x)
  let q := criticalRadius η
  have hqpos : 0 < q := (criticalRadius_trig hη).1
  have hturn : turning η q = 2 * q := turning_at_critical hη
  have hsucc (n : ℕ) (hr : a n ≤ turning η (a n)) : a (n + 1) = turning η (a n) - a n := by
    simpa only [a, Function.iterate_succ_apply'] using radius_step_of_reverses hp (orbit_unit hx η n) hr
  by_cases hland : ∃ N, a N = q
  · obtain ⟨N, hN⟩ := hland
    left
    have heq : ∀ n : ℕ, a (N + n) = q := by
      intro n
      induction n with
      | zero => simpa using hN
      | succ n ih =>
        rw [Nat.add_succ, hsucc (N + n) (by rw [ih, hturn]; linarith), ih, hturn]
        ring
    have hradius := congrArg cos hN
    change cos (radius p ((step p η)^[N] x)) = cos (criticalRadius η) at hradius
    have hqπ : q < π := by linarith [(criticalRadius_trig hη).2.1, pi_pos]
    have hc : cos (criticalRadius η) = -criticalHeight η :=
      cos_arccos (arccos_lt_pi.mp hqπ).le (arccos_pos.mp hqpos).le
    rw [cos_radius hp (orbit_unit hx η N), hc] at hradius
    have hcycle := (two_cycle_iff hp (orbit_unit hx η N) (by linarith : 0 < η)).2
      ⟨hη, neg_injective hradius⟩
    exact ⟨N, by simpa only [Function.iterate_succ_apply'] using hcycle.1,
      by simpa only [Function.iterate_succ_apply'] using hcycle.2, heq⟩
  · right
    have hnonlanding (n : ℕ) : a n ≠ q := fun h => hland ⟨n, h⟩
    have hlim : Tendsto a atTop (𝓝 q) := by
      rcases supercritical_basin hp hx hn hη with ⟨k, hk, _⟩ | ⟨_, _, _, _, _, _, _, _, h, _⟩
      · exact (hbasin k hk).elim
      · exact h
    have hpunctured : Tendsto a atTop (𝓝[≠] q) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within a hlim <|
        Eventually.of_forall hnonlanding
    have hbranch := hlim.eventually (eventually_radialStep_eq hη)
    have hnext : ∀ᶠ n in atTop, a (n + 1) = radialStep η (a n) := by
      filter_upwards [hbranch] with n hn'
      change radialStep η (a n) = turning η (a n) - a n at hn'
      have hnonneg : 0 ≤ radialStep η (a n) := abs_nonneg _
      have hr : a n ≤ turning η (a n) := sub_nonneg.mp (hn' ▸ hnonneg)
      exact (hsucc n hr).trans hn'.symm
    refine ⟨hnonlanding, ?_, ?_⟩
    · apply ((tendsto_signed_ratio hη).comp hpunctured).congr'
      filter_upwards [hnext] with n hn'
      change (radialStep η (a n) - q) / (a n - q) = (a (n + 1) - q) / (a n - q)
      rw [hn']
    · rintro rfl
      apply (tendsto_quadratic_ratio.2.comp hpunctured).congr'
      filter_upwards [hnext] with n hn'
      change (radialStep zeroMultiplierStep (a n) - q) / (a n - q) ^ 2 =
        (a (n + 1) - q) / (a n - q) ^ 2
      rw [hn']

end Orbit

end

end D5.S3.Geometry.Riemannian.SphericalHeightTwoCycleRate
