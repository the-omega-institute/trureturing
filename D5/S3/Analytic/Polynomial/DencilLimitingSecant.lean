/- GID: D5/S3/Analytic/Polynomial/DencilLimitingSecant
   generality: G
   mirror-B: D5/B/S3/Analytic/Polynomial/DencilLimitingSecant
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Explicit lower secants for Dencil's limiting correlation. -/

module

public import D5.S3.Analytic.Polynomial.DencilLimitingCorrelation
import all D5.S3.Analytic.Polynomial.DencilLimitingKernel
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Explicit lower secants for Dencil's limiting correlation

The two-term kernel bound for [equation (20.4)](https://arxiv.org/html/2612.04540v1#S20.E4)
can be integrated against a piecewise polynomial lower density after the change
of variables `v = (1-s)/(1+s)`.
-/

open Set MeasureTheory intervalIntegral

namespace D5.S3.Analytic.Polynomial.DencilEndpointMinimum

noncomputable section

private def secantSubstitution (s : ℝ) : ℝ := (1 - s) / (1 + s)

private def secantJacobian (s : ℝ) : ℝ := 2 / (1 + s) ^ 2

private theorem secantSubstitution_mem {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    secantSubstitution s ∈ Ioo (0 : ℝ) 1 := by
  have hd : 0 < 1 + s := by linarith [hs.1]
  exact ⟨div_pos (by linarith [hs.2]) hd, (div_lt_one hd).2 (by linarith [hs.1])⟩

private theorem hasDerivAt_secantSubstitution {s : ℝ} (hs : 0 ≤ s) :
    HasDerivAt secantSubstitution (-secantJacobian s) s := by
  have hd : 1 + s ≠ 0 := by linarith
  unfold secantSubstitution secantJacobian
  convert (((hasDerivAt_id s).const_sub 1).div ((hasDerivAt_id s).const_add 1) hd) using 1
  · rfl
  · simp only [id]; ring

private theorem continuousOn_secantSubstitution : ContinuousOn secantSubstitution (uIcc 0 1) := by
  rw [uIcc_of_le zero_le_one]
  unfold secantSubstitution
  exact ContinuousOn.div (by fun_prop) (by fun_prop) (fun s hs => by linarith [hs.1])

private theorem secantSubstitution_integral (f : ℝ → ℝ) :
    (∫ s : ℝ in 0..1, f (secantSubstitution s) * secantJacobian s) =
      ∫ v : ℝ in 0..1, f v := by
  have h := integral_comp_mul_deriv_of_deriv_nonpos (g := f)
    continuousOn_secantSubstitution
    (f' := fun s => -secantJacobian s)
    (fun s hs => hasDerivAt_secantSubstitution (by
      have h₀ := hs.1
      norm_num at h₀
      exact h₀.le))
    (fun s _ => neg_nonpos.mpr (by unfold secantJacobian; positivity))
  simp only [Function.comp_apply, mul_neg, intervalIntegral.integral_neg] at h
  have h₀ : secantSubstitution 0 = 1 := by norm_num [secantSubstitution]
  have h₁ : secantSubstitution 1 = 0 := by norm_num [secantSubstitution]
  rw [h₀, h₁, integral_symm (0 : ℝ) 1, neg_inj] at h
  exact h

private theorem secantSubstitution_factors {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    let v := secantSubstitution s
    (1 - s) / s = 2 * v / (1 - v) ∧
    (1 - s) * (4 * s * (1 - s ^ 2) / (1 + s) ^ 6) =
      v ^ 2 * (1 - v) * secantJacobian s ∧
    s / (1 + s) ^ 2 = (1 - v ^ 2) / 4 := by
  have hd : 1 + s ≠ 0 := by linarith [hs.1]
  have hv : 1 - secantSubstitution s = 2 * s / (1 + s) := by
    unfold secantSubstitution
    field_simp
    ring
  dsimp only
  rw [hv]
  refine ⟨?_, ?_, ?_⟩
  all_goals
    dsimp [secantSubstitution, secantJacobian]
    field_simp [hs.1.ne', hd]
    try ring

private theorem sine_secant_factor {t : ℝ} (ht : 0 < t) (ht₁ : t < 1) :
    1 - t ≤ Real.sin (Real.pi * t) / (Real.pi * t) := by
  have hsmall (y : ℝ) (hy : 0 ≤ y) (hy₁ : y ≤ 1 / 2) :
      Real.pi * y * (1 - y) ≤ Real.sin (Real.pi * y) := by
    have hpi : Real.pi ^ 2 ≤ 12 := by
      have hp : Real.pi ≤ 10 / 3 := by linarith [Real.pi_lt_d2]
      nlinarith only [pow_le_pow_left₀ Real.pi_pos.le hp 2]
    have hpy : Real.pi ^ 2 * y ≤ 6 := by
      linarith only [mul_le_mul_of_nonneg_right hpi hy, hy₁]
    have hcube := mul_le_mul_of_nonneg_right hpy (show 0 ≤ Real.pi * y ^ 2 by positivity)
    exact (by nlinarith only [hcube] : Real.pi * y * (1 - y) ≤
      Real.pi * y - (Real.pi * y) ^ 3 / 6).trans (Real.sin_ge_sub_cube (by positivity))
  apply (le_div_iff₀ (mul_pos Real.pi_pos ht)).2
  by_cases h : t ≤ 1 / 2
  · simpa only [mul_comm (1 - t)] using hsmall t ht.le h
  · have hs := hsmall (1 - t) (by linarith) (by linarith)
    rw [show Real.pi * (1 - t) = Real.pi - Real.pi * t by ring, Real.sin_pi_sub] at hs
    linear_combination hs

private theorem secant_weight_chord {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    1 + t * (1 - s) ≤ (1 - (1 - s) ^ (1 + t)) / s := by
  have ha : 0 < 1 - s := sub_pos.mpr hs.2
  have hconv := convexOn_exp.2 (mem_univ (Real.log (1 - s)))
    (mem_univ (Real.log (1 - s) * 2)) (show 0 ≤ 1 - t by linarith) ht
    (show (1 - t) + t = 1 by ring)
  simp only [smul_eq_mul] at hconv
  rw [show (1 - t) * Real.log (1 - s) + t * (Real.log (1 - s) * 2) =
      Real.log (1 - s) * (1 + t) by ring,
    ← Real.rpow_def_of_pos ha, ← Real.rpow_def_of_pos ha,
    Real.rpow_two, Real.exp_log ha] at hconv
  apply (le_div_iff₀ hs.1).2
  nlinarith only [hconv]

private theorem secant_weight_lower {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    (1 + secantSubstitution s) / 2 ≤ ((1 - (1 - s) ^ (1 + t)) / s) / (1 + t) := by
  have hts : 0 ≤ s * (1 - t) := mul_nonneg hs.1.le (by linarith)
  have hst : (2 - s) / 2 ≤ (1 + t * (1 - s)) / (1 + t) := by
    apply (le_div_iff₀ (by positivity : 0 < 1 + t)).2
    nlinarith only [hts]
  have hvs : secantSubstitution s ≤ 1 - s :=
    div_le_self (sub_nonneg.mpr hs.2.le) (by linarith [hs.1])
  exact (by linarith : (1 + secantSubstitution s) / 2 ≤ (2 - s) / 2) |>.trans
    (hst.trans (div_le_div_of_nonneg_right (secant_weight_chord hs ht ht₁) (by positivity)))

-- The first nonzero term of Mathlib's logarithm expansion, at (q-1)/(q+1).
private theorem secant_log_lower {q : ℝ} (hq : 1 ≤ q) :
    2 * (q - 1) / (q + 1) ≤ Real.log q := by
  have hd : 0 < q + 1 := by linarith
  let z := (q - 1) / (q + 1)
  have hz : 0 ≤ z := div_nonneg (by linarith) hd.le
  have hz₁ : z < 1 := (div_lt_one hd).2 (by linarith)
  have h := Real.sum_range_le_log_div hz hz₁ 1
  have hqz : (1 + z) / (1 - z) = q := by
    have hne : 1 - z ≠ 0 := by linarith
    apply (div_eq_iff hne).2
    dsimp [z]
    field_simp
    ring
  rw [hqz] at h
  norm_num at h
  calc
    2 * (q - 1) / (q + 1) = 2 * z := by dsimp [z]; ring
    _ ≤ 2 * (1 / 2 * Real.log q) := mul_le_mul_of_nonneg_left h (by norm_num)
    _ = _ := by ring

private def reflectedSecantDensity (t v : ℝ) : ℝ :=
  v ^ (2 + t) * (1 - v) ^ (1 - t) * (1 + t * v)

private theorem continuous_reflectedSecantDensity {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    Continuous (reflectedSecantDensity t) := by
  unfold reflectedSecantDensity
  exact ((Real.continuous_rpow_const (by linarith : 0 ≤ 2 + t)).mul
    ((Real.continuous_rpow_const (sub_nonneg.mpr ht₁)).comp
      (continuous_const.sub continuous_id))).mul (by fun_prop)

private theorem reflectedSecantDensity_eq (t : ℝ) {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    reflectedSecantDensity t v =
      v ^ 2 * (1 - v) * (v / (1 - v)) ^ t * (1 + t * v) := by
  rw [reflectedSecantDensity, Real.rpow_add hv.1, Real.rpow_two,
    Real.rpow_sub (sub_pos.mpr hv.2), Real.rpow_one,
    Real.div_rpow hv.1.le (sub_nonneg.mpr hv.2.le)]
  ring

private theorem reflected_log_bound {v : ℝ} (hv : v ∈ Ioo (0 : ℝ) 1) :
    2 * (2 * v - 1) ^ 2 ≤ (2 * v - 1) * Real.log (v / (1 - v)) := by
  have lower {w : ℝ} (hw : w ∈ Ioo (0 : ℝ) 1) (hw' : 1 / 2 ≤ w) :
      2 * (2 * w - 1) ≤ Real.log (w / (1 - w)) := by
    have hd := sub_pos.mpr hw.2
    have hq : 1 ≤ w / (1 - w) := (le_div_iff₀ hd).mpr (by linarith)
    have he : 2 * (w / (1 - w) - 1) / (w / (1 - w) + 1) = 2 * (2 * w - 1) := by
      field_simp [hd.ne', show w / (1 - w) + 1 ≠ 0 by linarith]
      ring
    rw [← he]
    exact secant_log_lower hq
  by_cases h : 1 / 2 ≤ v
  · nlinarith only [mul_le_mul_of_nonneg_left (lower hv h)
      (show 0 ≤ 2 * v - 1 by linarith)]
  · have hw : 1 - v ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
    have hl := lower hw (by linarith)
    rw [show 1 - (1 - v) = v by ring,
      Real.log_div (sub_pos.mpr hv.2).ne' hv.1.ne'] at hl
    rw [Real.log_div hv.1.ne' (sub_pos.mpr hv.2).ne']
    nlinarith only [mul_le_mul_of_nonneg_left hl (show 0 ≤ 1 - 2 * v by linarith)]

private theorem reflectedSecantDensity_pair {t v : ℝ} (ht : 0 ≤ t)
    (hv : v ∈ Ioo (0 : ℝ) 1) :
    v * (1 - v) *
      (1 + t * (v ^ 2 + (1 - v) ^ 2) + 2 * t * (1 + t) * (2 * v - 1) ^ 2) ≤
      reflectedSecantDensity t v + reflectedSecantDensity t (1 - v) := by
  have hw : 1 - v ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  let L := Real.log (v / (1 - v))
  have hq : 1 + t * L ≤ (v / (1 - v)) ^ t := by
    rw [Real.rpow_def_of_pos (div_pos hv.1 hw.1)]
    simpa only [add_comm, mul_comm, L] using Real.add_one_le_exp (t * L)
  have hq' : 1 - t * L ≤ ((1 - v) / v) ^ t := by
    have he : Real.log ((1 - v) / v) * t = -(t * L) := by
      dsimp [L]
      rw [Real.log_div hw.1.ne' hv.1.ne', Real.log_div hv.1.ne' hw.1.ne']
      ring
    rw [Real.rpow_def_of_pos (div_pos hw.1 hv.1), he, sub_eq_neg_add]
    exact Real.add_one_le_exp _
  have hL := mul_le_mul_of_nonneg_left (reflected_log_bound hv)
    (show 0 ≤ t * (1 + t) by positivity)
  rw [reflectedSecantDensity_eq t hv, reflectedSecantDensity_eq t hw,
    show 1 - (1 - v) = v by ring]
  calc
    _ ≤ v * (1 - v) *
        (1 + t * (v ^ 2 + (1 - v) ^ 2) + t * (1 + t) * ((2 * v - 1) * L)) := by
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg hv.1.le hw.1.le)
      dsimp only [L]
      linarith only [hL]
    _ = v ^ 2 * (1 - v) * (1 + t * L) * (1 + t * v) +
        (1 - v) ^ 2 * v * (1 - t * L) * (1 + t * (1 - v)) := by ring
    _ ≤ _ := by
      have hv₀ := hv.1.le
      have hw₀ := hw.1.le
      exact add_le_add
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hq (by positivity)) (by positivity))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hq' (by positivity)) (by positivity))

private theorem integral_reflectedSecantDensity_lower {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    (1 + t + (2 / 5) * t ^ 2) / 12 ≤ ∫ v in (0 : ℝ)..1, reflectedSecantDensity t v := by
  let P := reflectedSecantDensity t
  let p (v : ℝ) := v * (1 - v) *
    (1 + t * (v ^ 2 + (1 - v) ^ 2) + 2 * t * (1 + t) * (2 * v - 1) ^ 2)
  have hP : Continuous P := continuous_reflectedSecantDensity ht ht₁
  have hP' : Continuous (fun v => P (1 - v)) :=
    hP.comp (continuous_const.sub continuous_id)
  have hp : Continuous p := by unfold p; fun_prop
  have h := integral_mono_on_of_le_Ioo (μ := volume) zero_le_one
    (hp.intervalIntegrable 0 1)
    ((hP.add hP').intervalIntegrable 0 1) (fun _ hv => reflectedSecantDensity_pair ht hv)
  have hreflect : (∫ v in (0 : ℝ)..1, P (1 - v)) = ∫ v in (0 : ℝ)..1, P v := by
    simpa only [sub_self, sub_zero] using
      (integral_comp_sub_left (a := (0 : ℝ)) (b := 1) P 1)
  simp only [Pi.add_apply] at h
  rw [intervalIntegral.integral_add (hP.intervalIntegrable 0 1)
    (hP'.intervalIntegrable 0 1), hreflect] at h
  let a := 1 + t + 2 * t * (1 + t)
  let b := 2 * t + 8 * t * (1 + t)
  let F (v : ℝ) := a * (v ^ 2 / 2 - v ^ 3 / 3) - b * (v ^ 3 / 3 - v ^ 4 / 2 + v ^ 5 / 5)
  have hd (v : ℝ) : HasDerivAt F (p v) v := by
    unfold F
    have h₁ := ((hasDerivAt_pow 2 v).div_const 2).sub ((hasDerivAt_pow 3 v).div_const 3)
    have h₂ := (((hasDerivAt_pow 3 v).div_const 3).sub ((hasDerivAt_pow 4 v).div_const 2)).add
      ((hasDerivAt_pow 5 v).div_const 5)
    convert (h₁.const_mul a).sub (h₂.const_mul b) using 1
    simp only [p, a, b, Nat.cast_ofNat]
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun v _ => hd v)
    (hp.intervalIntegrable 0 1)] at h
  change _ ≤ ∫ v in (0 : ℝ)..1, P v
  dsimp [F, a, b] at h
  linarith only [h]

private theorem scaled_reflectedSecantDensity_lower_of_polynomial {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) {B : ℝ}
    (hpoly : B * (1 + t) ^ 2 ≤
      (1 + 2 * t / 3 + 2 * t ^ 2 / 9) * ((1 + t + (2 / 5) * t ^ 2) / 12)) :
    B ≤ ∫ v in (0 : ℝ)..1,
      ((2 : ℝ) ^ t / (1 + t) ^ 2) * reflectedSecantDensity t v := by
  have hlog : 2 / 3 ≤ Real.log 2 := by
    simpa only [show (2 * (2 - 1) / (2 + 1) : ℝ) = 2 / 3 by norm_num] using
      (secant_log_lower (q := 2) (by norm_num))
  have hpow : 1 + 2 * t / 3 + 2 * t ^ 2 / 9 ≤ (2 : ℝ) ^ t := by
    rw [Real.rpow_def_of_pos (by norm_num : 0 < (2 : ℝ))]
    refine le_trans ?_ ((Real.quadratic_le_exp_of_nonneg (x := 2 * t / 3) (by positivity)).trans
      (Real.exp_le_exp.mpr (by linarith only [mul_le_mul_of_nonneg_right hlog ht])))
    ring_nf
    exact le_rfl
  rw [intervalIntegral.integral_const_mul, div_mul_eq_mul_div]
  apply (le_div_iff₀ (by positivity)).mpr
  exact hpoly.trans (mul_le_mul hpow (integral_reflectedSecantDensity_lower ht ht₁)
    (by positivity) (by positivity))

private theorem scaled_reflectedSecantDensity_lower {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    (2 / 25 : ℝ) ≤ ∫ v in (0 : ℝ)..1,
      ((2 : ℝ) ^ t / (1 + t) ^ 2) * reflectedSecantDensity t v := by
  apply scaled_reflectedSecantDensity_lower_of_polynomial ht ht₁
  nlinarith only [sq_nonneg (t - 291 / 1184), pow_nonneg ht 4,
      mul_nonneg (sq_nonneg (t - 1 / 4)) (show 0 ≤ t + 1 / 2 by positivity)]
private theorem scaled_reflectedSecantDensity_lower_of_large_parameter {t : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1) (hbig : 17/20 ≤ t) :
    (179 / 2000 : ℝ) ≤ ∫ v in (0 : ℝ)..1,
      ((2 : ℝ) ^ t / (1 + t) ^ 2) * reflectedSecantDensity t v := by
  apply scaled_reflectedSecantDensity_lower_of_polynomial ht ht₁
  have hz : 0 ≤ t - 17/20 := by linarith
  nlinarith only [hz, pow_nonneg hz 2, pow_nonneg hz 3, pow_nonneg hz 4]

private theorem secant_power_lower {t q m : ℝ} (ht : 0 ≤ t) (ht₁ : t ≤ 1)
    (hq : 1 ≤ q) (hm : m ≤ 1) (hm' : 2 * m ≤ 1 + 2 * (q - 1) / (q + 1)) :
    m ≤ q ^ t / (1 + t) := by
  have hh : 2 * m ≤ 1 + Real.log q := by linarith only [hm', secant_log_lower hq]
  have he := Real.add_one_le_exp (Real.log q * t)
  rw [← Real.rpow_def_of_pos (by linarith : 0 < q)] at he
  apply (le_div_iff₀ (by positivity : 0 < 1 + t)).2
  nlinarith only [mul_le_mul_of_nonneg_right hm (show 0 ≤ 1 - t by linarith),
    mul_le_mul_of_nonneg_right hh ht, he]

private def secantDensity (v : ℝ) : ℝ :=
  if v ≤ 1 / 3 then (v ^ 3 + v ^ 4) / 2
  else if v ≤ 3 / 5 then v ^ 2 * (1 - v) * (7 * v - 1) / 4
  else v ^ 2 * (1 - v ^ 2) / 2

private theorem continuous_secantDensity : Continuous secantDensity := by
  unfold secantDensity
  have hm : Continuous (fun v : ℝ =>
      if v ≤ 3 / 5 then v ^ 2 * (1 - v) * (7 * v - 1) / 4 else v ^ 2 * (1 - v ^ 2) / 2) :=
    Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const
      (fun v hv => by change v = 3 / 5 at hv; rw [hv]; norm_num)
  exact Continuous.if_le (by fun_prop) hm continuous_id continuous_const
    (fun v hv => by change v = 1 / 3 at hv; rw [hv]; norm_num)

private theorem secantDensity_lower {s t : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1)
    (ht : 0 ≤ t) (ht₁ : t ≤ 1) :
    let v := secantSubstitution s
    let q := 2 * v / (1 - v)
    secantDensity v ≤ v ^ 2 * (1 - v) * (q ^ t / (1 + t)) *
      (((1 - (1 - s) ^ (1 + t)) / s) / (1 + t)) := by
  let v := secantSubstitution s
  let q := 2 * v / (1 - v)
  have hv : v ∈ Ioo (0 : ℝ) 1 := secantSubstitution_mem hs
  have hv₀ : 0 < v := hv.1
  have hv₁ := sub_pos.mpr hv.2
  have hvp : 0 < 1 + v := by positivity
  have hq : 0 < q := div_pos (by positivity : 0 < 2 * v) hv₁
  have hW := secant_weight_lower hs ht ht₁
  have hnorm : 0 ≤ q ^ t / (1 + t) := by positivity
  change secantDensity v ≤ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hW (by positivity))
  have hbase : 0 ≤ v ^ 2 * (1 - v) := by positivity
  have hlin : 0 ≤ (1 + v) / 2 := by positivity
  have lift (m : ℝ) (hm : m ≤ q ^ t / (1 + t)) :
      v ^ 2 * (1 - v) * m * ((1 + v) / 2) ≤
        v ^ 2 * (1 - v) * (q ^ t / (1 + t)) * ((1 + v) / 2) :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm hbase) hlin
  by_cases hlo : v ≤ 1 / 3
  · have hq₁ : q ≤ 1 := (div_le_one hv₁).2 (by linarith)
    have hqt : q ≤ q ^ t := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hq hq₁ ht₁
    have hbound : q / 2 ≤ q ^ t / (1 + t) := by
      apply (le_div_iff₀ (by positivity : 0 < 1 + t)).2
      nlinarith only [mul_nonneg hq.le (show 0 ≤ 1 - t by linarith), hqt]
    have heq : secantDensity v = v ^ 2 * (1 - v) * (q / 2) * ((1 + v) / 2) := by
      rw [secantDensity, ite_eq_left hlo]
      dsimp [q]
      field_simp
    exact heq ▸ lift (q / 2) hbound
  · have hq₁ : 1 ≤ q := (le_div_iff₀ hv₁).2 (by linarith)
    have hlog : 1 + 2 * (q - 1) / (q + 1) = (7 * v - 1) / (1 + v) := by
      have hd : q + 1 ≠ 0 := by linarith
      apply (eq_div_iff (by positivity : 1 + v ≠ 0)).2
      field_simp [hd]
      dsimp [q]
      field_simp
      ring
    by_cases hmid : v ≤ 3 / 5
    · let m := (7 * v - 1) / (2 * (1 + v))
      have hm : m ≤ 1 := (div_le_one (by positivity)).2 (by linarith : 7 * v - 1 ≤ 2 * (1 + v))
      have hm' : 2 * m ≤ 1 + 2 * (q - 1) / (q + 1) := by
        rw [hlog]
        dsimp [m]
        field_simp [hvp.ne']
        ring_nf
        exact le_rfl
      have heq : secantDensity v = v ^ 2 * (1 - v) * m * ((1 + v) / 2) := by
        rw [secantDensity, ite_eq_right hlo, ite_eq_left hmid]
        dsimp [m]
        field_simp [hvp.ne']
        ring
      exact heq ▸ lift m (secant_power_lower ht ht₁ hq₁ hm hm')
    · have hm' : 2 * (1 : ℝ) ≤ 1 + 2 * (q - 1) / (q + 1) := by
        rw [hlog]
        exact (le_div_iff₀ (by positivity)).2 (by linarith)
      have heq : secantDensity v = v ^ 2 * (1 - v) * 1 * ((1 + v) / 2) := by
        rw [secantDensity, ite_eq_right hlo, ite_eq_right hmid]
        ring
      exact heq ▸ lift 1 (secant_power_lower ht ht₁ hq₁ le_rfl hm')

private theorem integral_secantDensity_pieces {w : ℝ → ℝ} (hw : Continuous w) :
    (∫ v : ℝ in 0..1, w v * secantDensity v) =
      (∫ v : ℝ in 0..(1 / 3), w v * ((v ^ 3 + v ^ 4) / 2)) +
      (∫ v : ℝ in (1 / 3)..(3 / 5), w v * (v ^ 2 * (1 - v) * (7 * v - 1) / 4)) +
      (∫ v : ℝ in (3 / 5)..1, w v * (v ^ 2 * (1 - v ^ 2) / 2)) := by
  have hc : Continuous (fun v => w v * secantDensity v) := hw.mul continuous_secantDensity
  rw [← integral_add_adjacent_intervals (hc.intervalIntegrable 0 (3 / 5))
      (hc.intervalIntegrable (3 / 5) 1),
    ← integral_add_adjacent_intervals (hc.intervalIntegrable 0 (1 / 3))
      (hc.intervalIntegrable (1 / 3) (3 / 5))]
  have h₁ : (∫ v : ℝ in 0..(1 / 3), w v * secantDensity v) =
      ∫ v : ℝ in 0..(1 / 3), w v * ((v ^ 3 + v ^ 4) / 2) := by
    apply integral_congr_Ioo_of_le (by norm_num)
    intro v hv
    change w v * secantDensity v = _
    rw [secantDensity, ite_eq_left hv.2.le]
  have h₂ : (∫ v : ℝ in (1 / 3)..(3 / 5), w v * secantDensity v) =
      ∫ v : ℝ in (1 / 3)..(3 / 5), w v * (v ^ 2 * (1 - v) * (7 * v - 1) / 4) := by
    apply integral_congr_Ioo_of_le (by norm_num)
    intro v hv
    change w v * secantDensity v = _
    rw [secantDensity, ite_eq_right hv.1.not_ge, ite_eq_left hv.2.le]
  have h₃ : (∫ v : ℝ in (3 / 5)..1, w v * secantDensity v) =
      ∫ v : ℝ in (3 / 5)..1, w v * (v ^ 2 * (1 - v ^ 2) / 2) := by
    apply integral_congr_Ioo_of_le (by norm_num)
    intro v hv
    change w v * secantDensity v = _
    rw [secantDensity, ite_eq_right (by linarith [hv.1] : ¬v ≤ 1 / 3), ite_eq_right hv.1.not_ge]
  rw [h₁, h₂, h₃]

private theorem integral_secantDensity :
    (∫ v : ℝ in 0..1, secantDensity v) = 118129 / 2025000 := by
  have h := integral_secantDensity_pieces (w := fun _ => 1) continuous_const
  simp only [one_mul] at h
  rw [h]
  have h₁ (v : ℝ) : HasDerivAt (fun z : ℝ => z ^ 4 / 8 + z ^ 5 / 10)
      ((v ^ 3 + v ^ 4) / 2) v := by
    convert (((hasDerivAt_pow 4 v).div_const 8).add
      ((hasDerivAt_pow 5 v).div_const 10)) using 1
    ring
  have h₂ (v : ℝ) : HasDerivAt (fun z : ℝ => -7 * z ^ 5 / 20 + z ^ 4 / 2 - z ^ 3 / 12)
      (v ^ 2 * (1 - v) * (7 * v - 1) / 4) v := by
    convert (((((hasDerivAt_pow 5 v).const_mul (-7)).div_const 20).add
      ((hasDerivAt_pow 4 v).div_const 2)).sub ((hasDerivAt_pow 3 v).div_const 12)) using 1
    ring
  have h₃ (v : ℝ) : HasDerivAt (fun z : ℝ => z ^ 3 / 6 - z ^ 5 / 10)
      (v ^ 2 * (1 - v ^ 2) / 2) v := by
    convert (((hasDerivAt_pow 3 v).div_const 6).sub
      ((hasDerivAt_pow 5 v).div_const 10)) using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun v _ => h₁ v)
        ((by fun_prop : Continuous (fun v : ℝ => (v ^ 3 + v ^ 4) / 2)).intervalIntegrable _ _),
    integral_eq_sub_of_hasDerivAt (fun v _ => h₂ v)
      ((by fun_prop : Continuous (fun v : ℝ =>
        v ^ 2 * (1 - v) * (7 * v - 1) / 4)).intervalIntegrable _ _),
    integral_eq_sub_of_hasDerivAt (fun v _ => h₃ v)
      ((by fun_prop : Continuous (fun v : ℝ => v ^ 2 * (1 - v ^ 2) / 2)).intervalIntegrable _ _)]
  norm_num

private theorem integral_sq_mul_secantDensity :
    (∫ v : ℝ in 0..1, v ^ 2 * secantDensity v) = 8761331 / 318937500 := by
  rw [integral_secantDensity_pieces (w := fun v => v ^ 2) (by fun_prop)]
  have h₁ (v : ℝ) : HasDerivAt (fun z : ℝ => z ^ 6 / 12 + z ^ 7 / 14)
      (v ^ 2 * ((v ^ 3 + v ^ 4) / 2)) v := by
    convert (((hasDerivAt_pow 6 v).div_const 12).add
      ((hasDerivAt_pow 7 v).div_const 14)) using 1
    ring
  have h₂ (v : ℝ) : HasDerivAt (fun z : ℝ => -z ^ 7 / 4 + z ^ 6 / 3 - z ^ 5 / 20)
      (v ^ 2 * (v ^ 2 * (1 - v) * (7 * v - 1) / 4)) v := by
    convert (((((hasDerivAt_pow 7 v).neg).div_const 4).add
      ((hasDerivAt_pow 6 v).div_const 3)).sub ((hasDerivAt_pow 5 v).div_const 20)) using 1
    ring
  have h₃ (v : ℝ) : HasDerivAt (fun z : ℝ => z ^ 5 / 10 - z ^ 7 / 14)
      (v ^ 2 * (v ^ 2 * (1 - v ^ 2) / 2)) v := by
    convert (((hasDerivAt_pow 5 v).div_const 10).sub
      ((hasDerivAt_pow 7 v).div_const 14)) using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun v _ => h₁ v)
        ((by fun_prop : Continuous (fun v : ℝ =>
          v ^ 2 * ((v ^ 3 + v ^ 4) / 2))).intervalIntegrable _ _),
    integral_eq_sub_of_hasDerivAt (fun v _ => h₂ v)
      ((by fun_prop : Continuous (fun v : ℝ =>
        v ^ 2 * (v ^ 2 * (1 - v) * (7 * v - 1) / 4))).intervalIntegrable _ _),
    integral_eq_sub_of_hasDerivAt (fun v _ => h₃ v)
      ((by fun_prop : Continuous (fun v : ℝ =>
        v ^ 2 * (v ^ 2 * (1 - v ^ 2) / 2))).intervalIntegrable _ _)]
  norm_num

private theorem integral_fourth_mul_secantDensity :
    (∫ v : ℝ in 0..1, v ^ 4 * secantDensity v) = 13496953741 / 861131250000 := by
  rw [integral_secantDensity_pieces (w := fun v => v ^ 4) (by fun_prop)]
  have h₁ (v : ℝ) : HasDerivAt (fun z : ℝ => z ^ 8 / 16 + z ^ 9 / 18)
      (v ^ 4 * ((v ^ 3 + v ^ 4) / 2)) v := by
    convert (((hasDerivAt_pow 8 v).div_const 16).add
      ((hasDerivAt_pow 9 v).div_const 18)) using 1
    ring
  have h₂ (v : ℝ) : HasDerivAt (fun z : ℝ => -7 * z ^ 9 / 36 + z ^ 8 / 4 - z ^ 7 / 28)
      (v ^ 4 * (v ^ 2 * (1 - v) * (7 * v - 1) / 4)) v := by
    convert (((((hasDerivAt_pow 9 v).const_mul (-7)).div_const 36).add
      ((hasDerivAt_pow 8 v).div_const 4)).sub ((hasDerivAt_pow 7 v).div_const 28)) using 1
    ring
  have h₃ (v : ℝ) : HasDerivAt (fun z : ℝ => z ^ 7 / 14 - z ^ 9 / 18)
      (v ^ 4 * (v ^ 2 * (1 - v ^ 2) / 2)) v := by
    convert (((hasDerivAt_pow 7 v).div_const 14).sub
      ((hasDerivAt_pow 9 v).div_const 18)) using 1
    ring
  rw [integral_eq_sub_of_hasDerivAt (fun v _ => h₁ v)
        ((by fun_prop : Continuous (fun v : ℝ =>
          v ^ 4 * ((v ^ 3 + v ^ 4) / 2))).intervalIntegrable _ _),
    integral_eq_sub_of_hasDerivAt (fun v _ => h₂ v)
      ((by fun_prop : Continuous (fun v : ℝ =>
        v ^ 4 * (v ^ 2 * (1 - v) * (7 * v - 1) / 4))).intervalIntegrable _ _),
    integral_eq_sub_of_hasDerivAt (fun v _ => h₃ v)
      ((by fun_prop : Continuous (fun v : ℝ =>
        v ^ 4 * (v ^ 2 * (1 - v ^ 2) / 2))).intervalIntegrable _ _)]
  norm_num

private theorem integral_sq_one_sub_sq_mul_secantDensity :
    (∫ v : ℝ in 0..1, (1 - v ^ 2) ^ 2 * secantDensity v) =
      16420123591 / 861131250000 := by
  have h₀ := continuous_secantDensity.intervalIntegrable (μ := volume) 0 1
  have h₂ : IntervalIntegrable (fun v : ℝ => v ^ 2 * secantDensity v) volume 0 1 :=
    ((continuous_id.pow 2).mul continuous_secantDensity).intervalIntegrable 0 1
  have h₄ : IntervalIntegrable (fun v : ℝ => v ^ 4 * secantDensity v) volume 0 1 :=
    ((continuous_id.pow 4).mul continuous_secantDensity).intervalIntegrable 0 1
  simp_rw [show ∀ v, (1 - v ^ 2) ^ 2 * secantDensity v =
    (secantDensity v - 2 * (v ^ 2 * secantDensity v)) + v ^ 4 * secantDensity v by
    intro v; ring]
  rw [intervalIntegral.integral_add (h₀.sub (h₂.const_mul 2)) h₄,
    intervalIntegral.integral_sub h₀ (h₂.const_mul 2), intervalIntegral.integral_const_mul,
    integral_secantDensity, integral_sq_mul_secantDensity, integral_fourth_mul_secantDensity]
  norm_num

private theorem integral_secantDensity_corrected (ξ : ℝ) :
    (∫ v : ℝ in 0..1, secantDensity v * (1 + (3 * ξ / 4) * (1 - v ^ 2))) =
      118129 / 2025000 + (3 * ξ / 4) * (118129 / 2025000 - 8761331 / 318937500) := by
  have hp := continuous_secantDensity.intervalIntegrable (μ := volume) 0 1
  have hq : Continuous (fun v => v ^ 2 * secantDensity v) :=
    (continuous_id.pow 2).mul continuous_secantDensity
  have hqI := hq.intervalIntegrable (μ := volume) 0 1
  have heq (v : ℝ) : secantDensity v * (1 + (3 * ξ / 4) * (1 - v ^ 2)) =
      secantDensity v + (3 * ξ / 4) * (secantDensity v - v ^ 2 * secantDensity v) := by ring
  simp_rw [heq]
  rw [intervalIntegral.integral_add hp ((hp.sub hqI).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_sub hp hqI,
    integral_secantDensity, integral_sq_mul_secantDensity]

private theorem limiting_secant_of_density {t x q₂ : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) (hx : -1 < x) (hx₁ : x < 1) (hq₂ : q₂ ≤ 1)
    {L : ℝ → ℝ} (hcL : Continuous L) (hL : 0 ≤ ∫ v : ℝ in 0..1, L v)
    (hlower : ∀ s ∈ Ioo (0 : ℝ) 1,
      let v := secantSubstitution s
      let q := 2 * v / (1 - v)
      let W := (1 - (1 - s) ^ (1 + t)) / s
      L v ≤ v ^ 2 * (1 - v) * (q ^ t / (1 + t)) * (W / (1 + t)) *
        (1 + (3 * (x + 1) / 4) * (1 - v ^ 2) + (q₂ / 2) * ((x + 1) * (1 - v ^ 2)) ^ 2)) :
    (1 - t) * (∫ v : ℝ in 0..1, L v) ≤
      (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1) := by
  let ξ := x + 1
  let K (s : ℝ) := (4 * s * (1 - s ^ 2) / (1 + s) ^ 6) *
    (1 + 3 * s * ξ / (1 + s) ^ 2 + 8 * q₂ * (s * ξ / (1 + s) ^ 2) ^ 2)
  let F (s : ℝ) := limitingBetaWeight t s * K s / (1 + t) ^ 2
  have hξ : 0 ≤ ξ := by dsimp [ξ]; linarith
  have htpos : 0 < 1 + t := by positivity
  have hcK : ContinuousOn K (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    have hden (n : ℕ) : ∀ s ∈ Icc (0 : ℝ) 1, (1 + s) ^ n ≠ 0 :=
      fun s hs => pow_ne_zero n (by linarith [hs.1])
    dsimp [K]
    have hf : ContinuousOn (fun s : ℝ => s * ξ / (1 + s) ^ 2) (Icc 0 1) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) (hden 2)
    have hlin : ContinuousOn (fun s : ℝ => 3 * s * ξ / (1 + s) ^ 2) (Icc 0 1) :=
      ContinuousOn.div (by fun_prop) (by fun_prop) (hden 2)
    exact (ContinuousOn.div (by fun_prop) (by fun_prop) (hden 6)).mul
      ((continuousOn_const.add hlin).add ((hf.pow 2).const_mul (8 * q₂)))
  have hF : IntervalIntegrable F volume 0 1 :=
    ((limitingBetaWeight_intervalIntegrable ht ht₁).mul_continuousOn hcK).div_const _
  have hcJ : ContinuousOn secantJacobian (uIcc 0 1) := by
    rw [uIcc_of_le zero_le_one]
    unfold secantJacobian
    exact ContinuousOn.div continuousOn_const (by fun_prop)
      (fun s hs => pow_ne_zero 2 (by linarith [hs.1]))
  have hcompare : (∫ v : ℝ in 0..1, L v) ≤ ∫ s : ℝ in 0..1, F s := by
    rw [← secantSubstitution_integral L]
    refine integral_mono_on_of_le_Ioo zero_le_one
      ((hcL.comp_continuousOn continuousOn_secantSubstitution).mul hcJ).intervalIntegrable hF ?_
    intro s hs
    let v := secantSubstitution s
    let q := 2 * v / (1 - v)
    let W := (1 - (1 - s) ^ (1 + t)) / s
    have hJ : 0 ≤ secantJacobian s := by unfold secantJacobian; positivity
    obtain ⟨hq, hK, hCeq⟩ := secantSubstitution_factors hs
    have hbase : 0 < 1 - s := sub_pos.mpr hs.2
    have hW : limitingBetaWeight t s = (1 - s) * q ^ t * W := by
      have hq' : q ^ t = (1 - s) ^ t / s ^ t := by
        change (2 * secantSubstitution s / (1 - secantSubstitution s)) ^ t = _
        rw [← hq, Real.div_rpow hbase.le hs.1.le]
      calc
        limitingBetaWeight t s = (s ^ t)⁻¹ * ((1 - s) * (1 - s) ^ t) * W := by
          change s ^ (-t) * (1 - s) ^ (1 + t) * W = _
          congr 1
          rw [Real.rpow_add hbase, Real.rpow_one, Real.rpow_neg hs.1.le]
        _ = _ := by rw [hq']; ring
    have hK' : (1 + 3 * s * ξ / (1 + s) ^ 2 + 8 * q₂ * (s * ξ / (1 + s) ^ 2) ^ 2) =
        1 + (3 * ξ / 4) * (1 - v ^ 2) + (q₂ / 2) * (ξ * (1 - v ^ 2)) ^ 2 := by
      rw [show 3 * s * ξ / (1 + s) ^ 2 = (3 * ξ) * (s / (1 + s) ^ 2) by ring,
        show s * ξ / (1 + s) ^ 2 = ξ * (s / (1 + s) ^ 2) by ring, hCeq]
      change 1 + (3 * ξ) * ((1 - v ^ 2) / 4) +
        8 * q₂ * (ξ * ((1 - v ^ 2) / 4)) ^ 2 = _
      ring
    have hF' : F s = (v ^ 2 * (1 - v) * (q ^ t / (1 + t)) * (W / (1 + t))) *
        (1 + (3 * ξ / 4) * (1 - v ^ 2) + (q₂ / 2) * (ξ * (1 - v ^ 2)) ^ 2) * secantJacobian s := by
      dsimp only [F, K]
      rw [hW, hK']
      calc
        _ = ((1 - s) * (4 * s * (1 - s ^ 2) / (1 + s) ^ 6)) *
            (q ^ t * W * (1 + (3 * ξ / 4) * (1 - v ^ 2) + (q₂ / 2) * (ξ * (1 - v ^ 2)) ^ 2) /
              (1 + t) ^ 2) := by ring
        _ = _ := by
          rw [hK]
          change v ^ 2 * (1 - v) * secantJacobian s * _ = _
          field_simp [htpos.ne']
    change L v * secantJacobian s ≤ F s
    rw [hF']
    exact mul_le_mul_of_nonneg_right (hlower s hs) hJ
  have hnonneg := hL.trans hcompare
  have hsource := limitingCorrelationIntegral_secant_lower_with_quadratic ht ht₁ hx hx₁ hq₂
  have hnorm : Real.sin (Real.pi * t) / (Real.pi * t) *
      (∫ s : ℝ in 0..1, F s) =
        (Real.sin (Real.pi * t) / (Real.pi * t * (1 + t) ^ 2)) *
          (∫ s : ℝ in 0..1, limitingBetaWeight t s * K s) := by
    dsimp only [F]
    rw [intervalIntegral.integral_div]
    field_simp [Real.pi_pos.ne', ht.ne', htpos.ne']
  calc
    _ ≤ (1 - t) * (∫ s : ℝ in 0..1, F s) :=
      mul_le_mul_of_nonneg_left hcompare (sub_nonneg.mpr ht₁.le)
    _ ≤ Real.sin (Real.pi * t) / (Real.pi * t) * (∫ s : ℝ in 0..1, F s) :=
      mul_le_mul_of_nonneg_right (sine_secant_factor ht ht₁) hnonneg
    _ ≤ _ := by rw [hnorm]; exact hsource

/-- Integrate the piecewise polynomial lower density with its linear correction
in the distance `x + 1` from the left endpoint. -/
public theorem limitingCorrelationIntegral_secant_moments {t x : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) (hx : -1 < x) (hx₁ : x < 1) :
    (1 - t) * (118129 / 2025000 + (3 * (x + 1) / 4) *
      (118129 / 2025000 - 8761331 / 318937500)) ≤
      (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1) := by
  let L (v : ℝ) := secantDensity v * (1 + (3 * (x + 1) / 4) * (1 - v ^ 2))
  rw [← integral_secantDensity_corrected]
  refine limiting_secant_of_density ht ht₁ hx hx₁ (q₂ := 0) (by norm_num)
    (continuous_secantDensity.mul (by fun_prop)) ?_ ?_
  · rw [integral_secantDensity_corrected]
    have hdiff : (0 : ℝ) ≤ 118129 / 2025000 - 8761331 / 318937500 := by norm_num
    have hξ : 0 ≤ x + 1 := by linarith
    positivity
  · intro s hs
    let v := secantSubstitution s
    have hv : v ∈ Ioo (0 : ℝ) 1 := secantSubstitution_mem hs
    have hav : 0 ≤ 1 - v ^ 2 := sub_nonneg.mpr (pow_le_one₀ hv.1.le hv.2.le)
    have hξ : 0 ≤ x + 1 := by linarith
    simpa using mul_le_mul_of_nonneg_right (secantDensity_lower hs ht.le ht₁.le)
      (show 0 ≤ 1 + (3 * (x + 1) / 4) * (1 - v ^ 2) by positivity)

private theorem limiting_secant_reflection_with_mass {t x q₂ : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) (hx : -1 < x) (hx₁ : x < 1) (hq₂ : 0 ≤ q₂) (hq₂₁ : q₂ ≤ 1)
    {B : ℝ} (hB : 0 ≤ B)
    (hmass : B ≤ ∫ v in (0 : ℝ)..1, ((2 : ℝ) ^ t / (1 + t) ^ 2) * reflectedSecantDensity t v) :
    (B + (3 * (x + 1) / 4) * (118129 / 2025000 - 8761331 / 318937500)
      + (q₂ / 2) * (x + 1) ^ 2 * (16420123591 / 861131250000)) *
        (1 - t) ≤
      (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1) := by
  let L (v : ℝ) := ((2 : ℝ) ^ t / (1 + t) ^ 2) * reflectedSecantDensity t v
  let C (v : ℝ) := (3 * (x + 1) / 4) * (1 - v ^ 2) +
    (q₂ / 2) * ((x + 1) * (1 - v ^ 2)) ^ 2
  have hL : Continuous L := (continuous_reflectedSecantDensity ht.le ht₁.le).const_mul _
  have hC : Continuous (fun v => C v * secantDensity v) :=
    (show Continuous C by unfold C; fun_prop).mul continuous_secantDensity
  have hξ : 0 ≤ x + 1 := by linarith
  have hmoment : (∫ v in (0 : ℝ)..1, C v * secantDensity v) =
      (3 * (x + 1) / 4) * (118129 / 2025000 - 8761331 / 318937500)
      + (q₂ / 2) * (x + 1) ^ 2 * (16420123591 / 861131250000) := by
    have hlin : Continuous (fun v => (1 - v ^ 2) * secantDensity v) :=
      (by fun_prop : Continuous (fun v : ℝ => 1 - v ^ 2)).mul continuous_secantDensity
    have hquad : Continuous (fun v => (1 - v ^ 2) ^ 2 * secantDensity v) :=
      (by fun_prop : Continuous (fun v : ℝ => (1 - v ^ 2) ^ 2)).mul continuous_secantDensity
    simp_rw [show ∀ v, C v * secantDensity v =
      (3 * (x + 1) / 4) * ((1 - v ^ 2) * secantDensity v) +
        ((q₂ / 2) * (x + 1) ^ 2) * ((1 - v ^ 2) ^ 2 * secantDensity v) by
      intro v; dsimp [C]; ring]
    rw [intervalIntegral.integral_add ((hlin.const_mul _).intervalIntegrable _ _)
      ((hquad.const_mul _).intervalIntegrable _ _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_sq_one_sub_sq_mul_secantDensity]
    simp_rw [sub_mul, one_mul]
    have h₂ : IntervalIntegrable (fun v : ℝ => v ^ 2 * secantDensity v) volume 0 1 :=
      ((continuous_id.pow 2).mul continuous_secantDensity).intervalIntegrable 0 1
    rw [intervalIntegral.integral_sub (continuous_secantDensity.intervalIntegrable _ _) h₂,
      integral_secantDensity, integral_sq_mul_secantDensity]
  have hmass' : (B + (3 * (x + 1) / 4) *
        (118129 / 2025000 - 8761331 / 318937500) + (q₂ / 2) * (x + 1) ^ 2 * (16420123591 / 861131250000)) ≤
      ∫ v in (0 : ℝ)..1, L v + C v * secantDensity v := by
    rw [intervalIntegral.integral_add (hL.intervalIntegrable _ _) (hC.intervalIntegrable _ _),
      hmoment]
    linarith only [hmass]
  refine (mul_le_mul_of_nonneg_right hmass' (sub_nonneg.mpr ht₁.le)).trans ?_
  rw [mul_comm _ (1 - t)]
  refine limiting_secant_of_density ht ht₁ hx hx₁ hq₂₁ (hL.add hC) (hmass'.trans' ?_) ?_
  · have hmoment₀ : (0 : ℝ) ≤ 118129 / 2025000 - 8761331 / 318937500 := by norm_num
    exact add_nonneg (by positivity) (by positivity)
  intro s hs
  let v := secantSubstitution s
  let q := 2 * v / (1 - v)
  let W := (1 - (1 - s) ^ (1 + t)) / s
  have hv : v ∈ Ioo (0 : ℝ) 1 := secantSubstitution_mem hs
  have hv₀ := hv.1.le
  have hv₁ := sub_nonneg.mpr hv.2.le
  have hvs : v ≤ 1 - s :=
    div_le_self (sub_nonneg.mpr hs.2.le) (by linarith [hs.1])
  have hW : 1 + t * v ≤ W :=
    (add_le_add_right (mul_le_mul_of_nonneg_left hvs ht.le) 1).trans
      (secant_weight_chord hs ht.le ht₁.le)
  have hq : q ^ t = (2 : ℝ) ^ t * (v / (1 - v)) ^ t := by
    rw [show q = 2 * (v / (1 - v)) by dsimp [q]; ring, Real.mul_rpow (by norm_num)]
    exact div_nonneg hv.1.le (sub_nonneg.mpr hv.2.le)
  have hav : 0 ≤ 1 - v ^ 2 := sub_nonneg.mpr (pow_le_one₀ hv.1.le hv.2.le)
  have hCv : 0 ≤ C v := by dsimp [C]; positivity
  have hmain : L v ≤ v ^ 2 * (1 - v) * (q ^ t / (1 + t)) * (W / (1 + t)) := by
    dsimp only [L]
    rw [reflectedSecantDensity_eq t hv, hq]
    calc
      _ ≤ (2 ^ t / (1 + t) ^ 2) *
          (v ^ 2 * (1 - v) * (v / (1 - v)) ^ t * W) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hW (by positivity)) (by positivity)
      _ = _ := by field_simp
  have hP := mul_le_mul_of_nonneg_left (secantDensity_lower hs ht.le ht₁.le) hCv
  change C v * secantDensity v ≤
    C v * (v ^ 2 * (1 - v) * (q ^ t / (1 + t)) * (W / (1 + t))) at hP
  change L v + C v * secantDensity v ≤
    v ^ 2 * (1 - v) * (q ^ t / (1 + t)) * (W / (1 + t)) *
      (1 + (3 * (x + 1) / 4) * (1 - v ^ 2) + (q₂ / 2) * ((x + 1) * (1 - v ^ 2)) ^ 2)
  dsimp only [C] at hP ⊢
  linarith only [hmain, hP]

private theorem limiting_secant_reflection_with_quadratic_strong {t x q₂ : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) (hx : -1 < x) (hx₁ : x < 1) (hq₂ : 0 ≤ q₂) (hq₂₁ : q₂ ≤ 1) :
    (2 / 25 + (3 * (x + 1) / 4) * (118129 / 2025000 - 8761331 / 318937500)
      + (q₂ / 2) * (x + 1) ^ 2 * (16420123591 / 861131250000)) *
        (1 - t) ≤
      (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1) :=
  limiting_secant_reflection_with_mass ht ht₁ hx hx₁ hq₂ hq₂₁ (by norm_num)
    (scaled_reflectedSecantDensity_lower ht.le ht₁.le)

private theorem limiting_secant_reflection_with_quadratic_large_parameter {t x q₂ : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) (hbig : 17/20 ≤ t) (hx : -1 < x) (hx₁ : x < 1) (hq₂ : 0 ≤ q₂) (hq₂₁ : q₂ ≤ 1) :
    (179 / 2000 + (3 * (x + 1) / 4) * (118129 / 2025000 - 8761331 / 318937500)
      + (q₂ / 2) * (x + 1) ^ 2 * (16420123591 / 861131250000)) *
        (1 - t) ≤
      (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1) :=
  limiting_secant_reflection_with_mass ht ht₁ hx hx₁ hq₂ hq₂₁ (by norm_num)
    (scaled_reflectedSecantDensity_lower_of_large_parameter ht.le ht₁.le hbig)

private theorem limiting_secant_reflection_with_quadratic {t x q₂ : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) (hx : -1 < x) (hx₁ : x < 1) (hq₂ : 0 ≤ q₂) (hq₂₁ : q₂ ≤ 1) :
    (19 / 240 + (3 * (x + 1) / 4) * (118129 / 2025000 - 8761331 / 318937500)
      + (q₂ / 2) * (x + 1) ^ 2 * (16420123591 / 861131250000)) *
        (1 - t) ≤
      (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1) :=
  (mul_le_mul_of_nonneg_right (by linarith) (sub_nonneg.mpr ht₁.le)).trans
    (limiting_secant_reflection_with_quadratic_strong ht ht₁ hx hx₁ hq₂ hq₂₁)

private theorem limiting_secant_reflection_with_correction {t x : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) (hx : -1 < x) (hx₁ : x < 1) :
    (19 / 240 + (3 * (x + 1) / 4) * (118129 / 2025000 - 8761331 / 318937500)) *
        (1 - t) ≤
      (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1) := by
  simpa using limiting_secant_reflection_with_quadratic ht ht₁ hx hx₁ (q₂ := 0)
    (by norm_num) (by norm_num)

/-- The uniform reflected-density secant bound for the limiting correlation
in (20.4), together with the lower bound at distance at least `1/4`. -/
public theorem limitingCorrelationIntegral_secant_explicit {t x : ℝ}
    (ht : 0 < t) (ht₁ : t < 1) (hx : -1 < x) (hx₁ : x < 1) :
    (19 / 240) * (1 - t) ≤
      (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1) ∧
    (1 / 4 ≤ x + 1 → (8 / 125) * (1 - t) ≤
      (limitingCorrelationIntegral t x - limitingCorrelationIntegral t (-1)) / (x + 1)) := by
  have hC : 0 ≤ (3 * (x + 1) / 4) *
      (118129 / 2025000 - 8761331 / 318937500 : ℝ) :=
    mul_nonneg (by linarith) (by norm_num)
  have h := (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hC)
    (sub_nonneg.mpr ht₁.le)).trans (limiting_secant_reflection_with_correction ht ht₁ hx hx₁)
  exact ⟨h, fun _ => (mul_le_mul_of_nonneg_right (by norm_num)
    (sub_nonneg.mpr ht₁.le)).trans h⟩

end

end D5.S3.Analytic.Polynomial.DencilEndpointMinimum
