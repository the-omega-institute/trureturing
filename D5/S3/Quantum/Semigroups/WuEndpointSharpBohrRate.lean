/- GID: D5/S3/Quantum/Semigroups/WuEndpointSharpBohrRate
   generality: I
   mirror-B: D5/B/S3/Quantum/Semigroups/WuEndpointSharpBohrRate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sharp finite-exponent Bohr margin and its large-degree limit. -/

import D5.S3.Entropy.RenyiCombining.ArimotoHyperbolic
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic
import Batteries.Tactic.OpenPrivate

/-!
# Sharp logarithmic margin at the Wu endpoint

The Bohr factor is completed at the repeated spectral value by its divided
difference. The logarithmic margin is sharp along integer degrees at the
greatest allowed absolute frequency.
-/

open Filter Set
open scoped Topology
open D5.S3.Entropy.RenyiCombining.ArimotoHyperbolic (f)

namespace D5.S3.Quantum.Semigroups.WuEndpointSharpBohrRate

noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

/-- Wu's Bohr factor with its value at the repeated spectral argument. -/
def B (r v : ℝ) : ℝ :=
  if v = 0 then r - 1
  else Real.sinh ((1 - 1 / r) * (v / 2)) / Real.sinh ((1 / r) * (v / 2))

@[simp] private theorem B_zero (r : ℝ) : B r 0 = r - 1 := by simp [B]

/-- The log ratio determining twice the proposed endpoint time at the cap. -/
def G (p q v : ℝ) : ℝ := Real.log (B q v / B p v)

/-- The exact linear-degree logarithmic margin. -/
def K (p q v : ℝ) : ℝ := G p q v - (1 / p - 1 / q) * v

@[simp] private theorem K_zero (p q : ℝ) : K p q 0 = G p q 0 := by simp [K]

private theorem reciprocal_pos {r : ℝ} (hr : 1 < r) : 0 < 1 / r :=
  one_div_pos.mpr (by linarith)

private theorem complement_pos {r : ℝ} (hr : 1 < r) : 0 < 1 - 1 / r :=
  sub_pos.mpr ((div_lt_one (by linarith : 0 < r)).mpr hr)

private theorem sinh_pos_scaled {z v : ℝ} (hz : 0 < z) (hv : 0 < v) :
    0 < Real.sinh (z * (v / 2)) :=
  Real.sinh_pos_iff.mpr (mul_pos hz (div_pos hv zero_lt_two))

private theorem B_pos {r v : ℝ} (hr : 1 < r) (hv : 0 ≤ v) : 0 < B r v := by
  rcases eq_or_lt_of_le hv with h | h
  · rw [← h, B_zero]
    exact sub_pos.mpr hr
  · rw [B, if_neg h.ne']
    exact div_pos (sinh_pos_scaled (complement_pos hr) h)
      (sinh_pos_scaled (reciprocal_pos hr) h)

@[simp] private theorem G_zero (p q : ℝ) : G p q 0 = Real.log ((q - 1) / (p - 1)) := by
  simp [G]

private theorem scaled_sinh_hasDerivAt (z v : ℝ) :
    HasDerivAt (fun w : ℝ => Real.sinh (z * (w / 2)))
      (Real.cosh (z * (v / 2)) * (z / 2)) v := by
  simpa only [id_eq, div_eq_mul_inv, one_mul] using
    (((hasDerivAt_id v).div_const 2).const_mul z).sinh

private def sinhSlope (z : ℝ) : ℝ → ℝ :=
  dslope (fun w : ℝ => Real.sinh (z * (w / 2))) 0

private theorem sinhSlope_zero (z : ℝ) : sinhSlope z 0 = z / 2 := by
  rw [sinhSlope, dslope_same, (scaled_sinh_hasDerivAt z 0).deriv]
  simp

private theorem mul_sinhSlope (z v : ℝ) : v * sinhSlope z v = Real.sinh (z * (v / 2)) := by
  simpa [sinhSlope, smul_eq_mul] using
    sub_smul_dslope (fun w : ℝ => Real.sinh (z * (w / 2))) 0 v

private theorem B_eq_dslope_ratio {r : ℝ} (hr : 1 < r) (v : ℝ) :
    B r v = sinhSlope (1 - 1 / r) v / sinhSlope (1 / r) v := by
  by_cases hv : v = 0
  · subst v
    rw [B_zero, sinhSlope_zero (1 - 1 / r), sinhSlope_zero (1 / r)]
    have hr0 : r ≠ 0 := by linarith
    field_simp [hr0] <;> ring
  · rw [B, if_neg hv, ← mul_sinhSlope (1 - 1 / r) v, ← mul_sinhSlope (1 / r) v]
    exact mul_div_mul_left _ _ hv

private theorem B_continuousAt_zero {r : ℝ} (hr : 1 < r) : ContinuousAt (B r) 0 := by
  have h (z : ℝ) : ContinuousAt (sinhSlope z) 0 :=
    continuousAt_dslope_same.mpr (scaled_sinh_hasDerivAt z 0).differentiableAt
  have hne : sinhSlope (1 / r) 0 ≠ 0 := by
    rw [sinhSlope_zero]
    exact (div_pos (reciprocal_pos hr) zero_lt_two).ne'
  rw [show B r = fun v => sinhSlope (1 - 1 / r) v / sinhSlope (1 / r) v from
    funext (B_eq_dslope_ratio hr)]
  exact (h _).div (h _) hne

private theorem G_continuousAt_zero {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    ContinuousAt (G p q) 0 := by
  have hBp := B_pos hp (le_refl (0 : ℝ))
  have hBq := B_pos hq (le_refl (0 : ℝ))
  exact (Real.continuousAt_log (div_pos hBq hBp).ne').comp
    ((B_continuousAt_zero hq).div (B_continuousAt_zero hp) hBp.ne')

private theorem G_eq_log_sinh {p q v : ℝ} (hp : 1 < p) (hq : 1 < q) (hv : 0 < v) :
    G p q v =
      (Real.log (Real.sinh ((1 - 1 / q) * (v / 2))) -
        Real.log (Real.sinh ((1 / q) * (v / 2)))) -
      (Real.log (Real.sinh ((1 - 1 / p) * (v / 2))) -
        Real.log (Real.sinh ((1 / p) * (v / 2)))) := by
  rw [G, Real.log_div (B_pos hq hv.le).ne' (B_pos hp hv.le).ne']
  simp only [B, if_neg hv.ne',
    Real.log_div (sinh_pos_scaled (complement_pos hq) hv).ne'
      (sinh_pos_scaled (reciprocal_pos hq) hv).ne',
    Real.log_div (sinh_pos_scaled (complement_pos hp) hv).ne'
      (sinh_pos_scaled (reciprocal_pos hp) hv).ne']

private theorem log_sinh_hasDerivAt {z v : ℝ} (hz : 0 < z) (hv : 0 < v) :
    HasDerivAt (fun w : ℝ => Real.log (Real.sinh (z * (w / 2)))) (f (v / 2) z / 2) v := by
  convert (scaled_sinh_hasDerivAt z v).log (sinh_pos_scaled hz hv).ne' using 1
  unfold f
  ring

private theorem G_hasDerivAt {p q v : ℝ} (hp : 1 < p) (hq : 1 < q) (hv : 0 < v) :
    HasDerivAt (G p q)
      (f (v / 2) (1 - 1 / q) / 2 - f (v / 2) (1 / q) / 2 -
        (f (v / 2) (1 - 1 / p) / 2 - f (v / 2) (1 / p) / 2)) v := by
  have hq' := (log_sinh_hasDerivAt (complement_pos hq) hv).sub
    (log_sinh_hasDerivAt (reciprocal_pos hq) hv)
  have hp' := (log_sinh_hasDerivAt (complement_pos hp) hv).sub
    (log_sinh_hasDerivAt (reciprocal_pos hp) hv)
  apply (hq'.sub hp').congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hv] with w hw
  exact G_eq_log_sinh hp hq hw

open private f_strictMonoOn from D5.S3.Entropy.RenyiCombining.ArimotoHyperbolic

private theorem strictMonoOn_G {p q : ℝ} (hp : 1 < p) (hpq : p < q) :
    StrictMonoOn (G p q) (Ici 0) := by
  have hq := hp.trans hpq
  have hu := one_div_lt_one_div_of_lt (show 0 < p by linarith) hpq
  refine strictMonoOn_of_deriv_pos (convex_Ici 0) ?_ ?_
  · intro v hv
    rcases eq_or_lt_of_le (mem_Ici.mp hv) with h | h
    · rw [← h]
      exact (G_continuousAt_zero hp hq).continuousWithinAt
    · exact (G_hasDerivAt hp hq h).continuousAt.continuousWithinAt
  · intro v hv
    rw [interior_Ici] at hv
    have hv' : 0 < v := hv
    have hm := f_strictMonoOn (div_pos hv' zero_lt_two)
    have h₁ := hm (complement_pos hp) (complement_pos hq)
      (sub_lt_sub_left hu 1)
    have h₂ := hm (reciprocal_pos hq) (reciprocal_pos hp) hu
    rw [(G_hasDerivAt hp hq hv').deriv]
    linarith

private def logTail (z v : ℝ) : ℝ := Real.log (1 - Real.exp (-(z * v)))

private theorem tail_pos {z v : ℝ} (hz : 0 < z) (hv : 0 < v) :
    0 < 1 - Real.exp (-(z * v)) :=
  sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos (mul_pos hz hv)))

private theorem log_sinh_eq_logTail {z v : ℝ} (hz : 0 < z) (hv : 0 < v) :
    Real.log (Real.sinh (z * (v / 2))) = z * (v / 2) - Real.log 2 + logTail z v := by
  have he : Real.exp (z * (v / 2)) * Real.exp (-(z * v)) = Real.exp (-(z * (v / 2))) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hs : Real.sinh (z * (v / 2)) =
      (Real.exp (z * (v / 2)) / 2) * (1 - Real.exp (-(z * v))) := by
    rw [Real.sinh_eq, mul_sub, mul_one, div_mul_eq_mul_div₀, he]
    ring
  rw [hs, Real.log_mul (div_pos (Real.exp_pos _) zero_lt_two).ne' (tail_pos hz hv).ne',
    Real.log_div (Real.exp_ne_zero _) two_ne_zero, Real.log_exp, logTail]

private theorem K_eq_logTail {p q v : ℝ} (hp : 1 < p) (hq : 1 < q) (hv : 0 < v) :
    K p q v =
      (logTail (1 - 1 / q) v - logTail (1 - 1 / p) v) +
      (logTail (1 / p) v - logTail (1 / q) v) := by
  rw [K, G_eq_log_sinh hp hq hv, log_sinh_eq_logTail (complement_pos hq) hv,
    log_sinh_eq_logTail (reciprocal_pos hq) hv, log_sinh_eq_logTail (complement_pos hp) hv,
    log_sinh_eq_logTail (reciprocal_pos hp) hv]
  ring

private theorem logTail_lt {z w v : ℝ} (hz : 0 < z) (hzw : z < w) (hv : 0 < v) :
    logTail z v < logTail w v := by
  unfold logTail
  apply Real.log_lt_log (tail_pos hz hv)
  exact sub_lt_sub_left (Real.exp_lt_exp.mpr (neg_lt_neg (mul_lt_mul_of_pos_right hzw hv))) 1

private theorem K_pos {p q v : ℝ} (hp : 1 < p) (hpq : p < q) (hv : 0 ≤ v) :
    0 < K p q v := by
  rcases eq_or_lt_of_le hv with h | h
  · rw [← h, K_zero, G_zero]
    exact Real.log_pos ((one_lt_div (sub_pos.mpr hp)).mpr (sub_lt_sub_right hpq 1))
  · have hq := hp.trans hpq
    have hu := one_div_lt_one_div_of_lt (show 0 < p by linarith) hpq
    rw [K_eq_logTail hp hq h]
    exact add_pos (sub_pos.mpr (logTail_lt (complement_pos hp) (sub_lt_sub_left hu 1) h))
      (sub_pos.mpr (logTail_lt (reciprocal_pos hq) hu h))

private theorem G_pos {p q v : ℝ} (hp : 1 < p) (hpq : p < q) (hv : 0 ≤ v) :
    0 < G p q v := by
  have h₀ : 0 < G p q 0 := by
    rw [← K_zero]
    exact K_pos hp hpq le_rfl
  exact h₀.trans_le ((strictMonoOn_G hp hpq).monotoneOn (mem_Ici.mpr le_rfl) (mem_Ici.mpr hv) hv)

private theorem exp_sub_one_pos {x : ℝ} (hx : 0 < x) : 0 < Real.exp x - 1 :=
  sub_pos.mpr (Real.one_lt_exp_iff.mpr hx)

private theorem logTail_hasDerivAt {z v : ℝ} (hz : 0 < z) (hv : 0 < v) :
    HasDerivAt (logTail z) (z / (Real.exp (z * v) - 1)) v := by
  have hd : HasDerivAt (logTail z)
      (Real.exp (-(z * v)) * z / (1 - Real.exp (-(z * v)))) v := by
    simpa only [logTail, id_eq, mul_one, Pi.neg_apply, mul_neg, neg_neg] using
      ((((hasDerivAt_id v).const_mul z).neg.exp).const_sub 1).log (tail_pos hz hv).ne'
  have hne := (tail_pos hz hv).ne'
  rw [Real.exp_neg] at hne
  have he : Real.exp (-(z * v)) * z / (1 - Real.exp (-(z * v))) =
      z / (Real.exp (z * v) - 1) := by
    rw [Real.exp_neg]
    field_simp [hne, Real.exp_ne_zero (z * v), (exp_sub_one_pos (mul_pos hz hv)).ne'] <;> ring
  rwa [he] at hd

private theorem logTail_deriv_lt {z w v : ℝ} (hz : 0 < z) (hzw : z < w) (hv : 0 < v) :
    w / (Real.exp (w * v) - 1) < z / (Real.exp (z * v) - 1) := by
  have hzv := mul_pos hz hv
  have hwv := mul_pos (hz.trans hzw) hv
  have hs : (Real.exp (z * v) - 1) / (z * v) < (Real.exp (w * v) - 1) / (w * v) := by
    simpa only [Real.exp_zero, sub_zero] using
      (strictConvexOn_exp.secant_strict_mono
        (mem_univ (0 : ℝ)) (mem_univ (z * v)) (mem_univ (w * v))
        hzv.ne' hwv.ne' (mul_lt_mul_of_pos_right hzw hv))
  have hm := (div_lt_div_iff₀ hzv hwv).mp hs
  apply (div_lt_div_iff₀ (exp_sub_one_pos hwv) (exp_sub_one_pos hzv)).mpr
  refine lt_of_mul_lt_mul_right ?_ hv.le
  calc
    (w * (Real.exp (z * v) - 1)) * v = (Real.exp (z * v) - 1) * (w * v) := by ring
    _ < (Real.exp (w * v) - 1) * (z * v) := hm
    _ = (z * (Real.exp (w * v) - 1)) * v := by ring

private theorem K_hasDerivAt {p q v : ℝ} (hp : 1 < p) (hq : 1 < q) (hv : 0 < v) :
    HasDerivAt (K p q)
      (((1 - 1 / q) / (Real.exp ((1 - 1 / q) * v) - 1) -
        (1 - 1 / p) / (Real.exp ((1 - 1 / p) * v) - 1)) +
      ((1 / p) / (Real.exp ((1 / p) * v) - 1) -
        (1 / q) / (Real.exp ((1 / q) * v) - 1))) v := by
  have h₁ := (logTail_hasDerivAt (complement_pos hq) hv).sub
    (logTail_hasDerivAt (complement_pos hp) hv)
  have h₂ := (logTail_hasDerivAt (reciprocal_pos hp) hv).sub
    (logTail_hasDerivAt (reciprocal_pos hq) hv)
  apply (h₁.add h₂).congr_of_eventuallyEq
  filter_upwards [gt_mem_nhds hv] with w hw
  exact K_eq_logTail hp hq hw

private theorem strictAntiOn_K {p q : ℝ} (hp : 1 < p) (hpq : p < q) :
    StrictAntiOn (K p q) (Ici 0) := by
  have hq := hp.trans hpq
  have hu := one_div_lt_one_div_of_lt (show 0 < p by linarith) hpq
  refine strictAntiOn_of_deriv_neg (convex_Ici 0) ?_ ?_
  · intro v hv
    rcases eq_or_lt_of_le (mem_Ici.mp hv) with h | h
    · rw [← h]
      have hc : ContinuousAt (fun w : ℝ => (1 / p - 1 / q) * w) 0 :=
        continuousAt_const.mul continuousAt_id
      exact ((G_continuousAt_zero hp hq).sub hc).continuousWithinAt
    · exact (K_hasDerivAt hp hq h).continuousAt.continuousWithinAt
  · intro v hv
    rw [interior_Ici] at hv
    have hv' : 0 < v := hv
    rw [(K_hasDerivAt hp hq hv').deriv]
    exact add_neg (sub_neg.mpr (logTail_deriv_lt (complement_pos hp) (sub_lt_sub_left hu 1) hv'))
      (sub_neg.mpr (logTail_deriv_lt (reciprocal_pos hq) hu hv'))

/-- The coefficient of the linear term subtracted in the endpoint bound is exact. -/
theorem endpoint_bound {p q β ℓ v : ℝ} (hp : 1 < p) (hpq : p < q)
    (hβ : 0 ≤ β) (hℓ : 2 ≤ ℓ) (hv : 0 ≤ v) (hvβ : v ≤ ℓ * β) :
    G p q v ≤ ℓ * G p q β - (ℓ - 1) * K p q β := by
  have hβℓ : β ≤ ℓ * β := by
    simpa using mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ ℓ by linarith) hβ
  have hcap : ℓ * β ∈ Ici (0 : ℝ) := hβ.trans hβℓ
  have hG := (strictMonoOn_G hp hpq).monotoneOn (mem_Ici.mpr hv) hcap hvβ
  have hK := (strictAntiOn_K hp hpq).antitoneOn (mem_Ici.mpr hβ) hcap hβℓ
  calc
    G p q v ≤ G p q (ℓ * β) := hG
    _ = K p q (ℓ * β) + (1 / p - 1 / q) * (ℓ * β) := by unfold K; ring
    _ ≤ K p q β + (1 / p - 1 / q) * (ℓ * β) := add_le_add_right hK _
    _ = ℓ * G p q β - (ℓ - 1) * K p q β := by unfold K; ring

/-- Exact equality at the repeated frequency for a zero cap. -/
private theorem endpoint_bound_zero_cap (p q ℓ : ℝ) :
    G p q 0 = ℓ * G p q 0 - (ℓ - 1) * K p q 0 := by
  rw [K_zero]
  ring

private theorem damped_factor_eq {p q β ℓ v : ℝ} (hp : 1 < p) (hq : 1 < q) (hv : 0 ≤ v) :
    Real.exp (-(ℓ * G p q β)) * B q v = B p v * Real.exp (G p q v - ℓ * G p q β) := by
  have hBp := B_pos hp hv
  have hratio : Real.exp (G p q v) = B q v / B p v :=
    Real.exp_log (div_pos (B_pos hq hv) hBp)
  rw [sub_eq_add_neg, Real.exp_add, hratio, ← mul_assoc, mul_div_cancel₀ _ hBp.ne',
    mul_comm (Real.exp (-(ℓ * G p q β))) (B q v)]

/-- Quadratic deficit coefficient with degree damping at time `G p q β / 2`. -/
theorem endpoint_quadratic_bound {p q β ℓ v : ℝ} (hp : 1 < p) (hpq : p < q)
    (hβ : 0 ≤ β) (hℓ : 2 ≤ ℓ) (hv : 0 ≤ v) (hvβ : v ≤ ℓ * β) :
    B p v * (1 - Real.exp (-((ℓ - 1) * K p q β))) / 2 ≤
      (B p v - Real.exp (-(ℓ * G p q β)) * B q v) / 2 := by
  have hExp : Real.exp (G p q v - ℓ * G p q β) ≤
      Real.exp (-((ℓ - 1) * K p q β)) := by
    apply Real.exp_le_exp.mpr
    linarith only [endpoint_bound hp hpq hβ hℓ hv hvβ]
  rw [damped_factor_eq hp (hp.trans hpq) hv, mul_sub, mul_one]
  exact div_le_div_of_nonneg_right
    (sub_le_sub_left (mul_le_mul_of_nonneg_left hExp (B_pos hp hv).le) _) (by norm_num)

/-- At zero cap the quadratic estimate is an equality, in every degree. -/
theorem endpoint_quadratic_eq_zero_cap {p q ℓ : ℝ} (hp : 1 < p) (hpq : p < q) :
    B p 0 * (1 - Real.exp (-((ℓ - 1) * K p q 0))) / 2 =
      (B p 0 - Real.exp (-(ℓ * G p q 0)) * B q 0) / 2 := by
  have h : G p q 0 - ℓ * G p q 0 = -((ℓ - 1) * K p q 0) := by
    linarith only [endpoint_bound_zero_cap p q ℓ]
  rw [damped_factor_eq hp (hp.trans hpq) le_rfl, h, mul_sub, mul_one]

private theorem logTail_tendsto_zero {z : ℝ} (hz : 0 < z) :
    Tendsto (logTail z) atTop (𝓝 0) := by
  have h₁ : Tendsto (fun v : ℝ => z * v) atTop atTop := tendsto_id.const_mul_atTop hz
  have h₂ := Real.tendsto_exp_neg_atTop_nhds_zero.comp h₁
  have h₃ : Tendsto (fun v : ℝ => 1 - Real.exp (-(z * v))) atTop (𝓝 1) := by
    simpa only [Function.comp_def, sub_zero] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub h₂
  simpa only [logTail, Function.comp_def, Real.log_one] using
    (Real.continuousAt_log one_ne_zero).tendsto.comp h₃

private theorem K_tendsto_zero {p q : ℝ} (hp : 1 < p) (hq : 1 < q) :
    Tendsto (K p q) atTop (𝓝 0) := by
  have h₁ := (logTail_tendsto_zero (complement_pos hq)).sub
    (logTail_tendsto_zero (complement_pos hp))
  have h₂ := (logTail_tendsto_zero (reciprocal_pos hp)).sub
    (logTail_tendsto_zero (reciprocal_pos hq))
  have h := (h₁.add h₂).congr' <| (eventually_gt_atTop (0 : ℝ)).mono fun _ hv =>
    (K_eq_logTail hp hq hv).symm
  simpa only [sub_self, add_zero] using h

private theorem margin_div_eq {p q β ℓ : ℝ} (hℓ : ℓ ≠ 1) :
    (ℓ * G p q β - G p q (ℓ * β)) / (ℓ - 1) =
      K p q β + (K p q β - K p q (ℓ * β)) * (ℓ - 1)⁻¹ := by
  unfold K
  field_simp [sub_ne_zero.mpr hℓ] <;> ring

/-- The normalized logarithmic margin on the cap ray converges to the exact rate. -/
theorem margin_tendsto_at_cap {p q β : ℝ} (hp : 1 < p) (hpq : p < q) (hβ : 0 ≤ β) :
    Tendsto (fun ℓ : ℝ => (ℓ * G p q β - G p q (ℓ * β)) / (ℓ - 1))
      atTop (𝓝 (K p q β)) := by
  rcases eq_or_lt_of_le hβ with h | h
  · subst β
    refine (tendsto_const_nhds (x := K p q 0)).congr' ?_
    filter_upwards [eventually_ne_atTop (1 : ℝ)] with ℓ hℓ
    change K p q 0 = (ℓ * G p q 0 - G p q (ℓ * 0)) / (ℓ - 1)
    rw [margin_div_eq hℓ]
    simp only [mul_zero, sub_self, zero_mul, add_zero]
  · have hcap : Tendsto (fun ℓ : ℝ => ℓ * β) atTop atTop :=
      tendsto_id.atTop_mul_const h
    have hK := (K_tendsto_zero hp (hp.trans hpq)).comp hcap
    have hTop : Tendsto (fun ℓ : ℝ => ℓ - 1) atTop atTop := by
      simpa only [sub_eq_add_neg] using
        (tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_id)
    have hInv := tendsto_inv_atTop_zero.comp hTop
    have hSub := (tendsto_const_nhds (x := K p q β)).sub hK
    have hLimit : Tendsto (fun ℓ : ℝ =>
        K p q β + (K p q β - K p q (ℓ * β)) * (ℓ - 1)⁻¹) atTop (𝓝 (K p q β)) := by
      simpa only [Function.comp_def, sub_zero, mul_zero, add_zero] using
        (hSub.mul hInv).const_add (K p q β)
    refine hLimit.congr' ?_
    filter_upwards [eventually_ne_atTop (1 : ℝ)] with ℓ hℓ
    exact (margin_div_eq hℓ).symm

/-- The greatest universal logarithmic margin per extra degree, even when the
degrees are restricted to natural numbers. -/
theorem exact_margin_isGreatest {p q β : ℝ} (hp : 1 < p) (hpq : p < q) (hβ : 0 ≤ β) :
    IsGreatest {c : ℝ | ∀ n : ℕ, 2 ≤ n → ∀ v : ℝ, 0 ≤ v → v ≤ (n : ℝ) * β →
      G p q v ≤ (n : ℝ) * G p q β - ((n : ℝ) - 1) * c} (K p q β) := by
  constructor
  · intro n hn v hv hvβ
    exact endpoint_bound hp hpq hβ (by exact_mod_cast hn) hv hvβ
  · intro c hc
    have hNat := (margin_tendsto_at_cap hp hpq hβ).comp
      (tendsto_natCast_atTop_atTop (R := ℝ))
    apply ge_of_tendsto hNat
    filter_upwards [eventually_ge_atTop (2 : ℕ)] with n hn
    have hn' : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have h₁ := hc n hn ((n : ℝ) * β) (mul_nonneg (Nat.cast_nonneg n) hβ) le_rfl
    change c ≤ ((n : ℝ) * G p q β - G p q ((n : ℝ) * β)) / ((n : ℝ) - 1)
    apply (le_div_iff₀ (show 0 < (n : ℝ) - 1 by linarith)).mpr
    linarith only [h₁, mul_comm c ((n : ℝ) - 1)]

/-- The sharp margin as a fraction of twice the endpoint time. -/
theorem exact_relative_margin_isGreatest {p q β : ℝ} (hp : 1 < p) (hpq : p < q) (hβ : 0 ≤ β) :
    IsGreatest {η : ℝ | ∀ n : ℕ, 2 ≤ n → ∀ v : ℝ, 0 ≤ v → v ≤ (n : ℝ) * β →
      G p q v ≤ (n : ℝ) * G p q β - ((n : ℝ) - 1) * (η * G p q β)}
      (K p q β / G p q β) := by
  have hG := G_pos hp hpq hβ
  have hK := exact_margin_isGreatest hp hpq hβ
  constructor
  · intro n hn v hv hvβ
    rw [div_mul_cancel₀ _ hG.ne']
    exact hK.1 n hn v hv hvβ
  · intro η hη
    apply (le_div_iff₀ hG).mpr
    exact hK.2 hη


end

end D5.S3.Quantum.Semigroups.WuEndpointSharpBohrRate
