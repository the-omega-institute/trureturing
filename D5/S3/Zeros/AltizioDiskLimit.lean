/- GID: D5/S3/Zeros/AltizioDiskLimit
   generality: I
   mirror-B: D5/B/S3/Zeros/AltizioDiskLimit
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds,mathlib/module/Mathlib.Tactic.FieldSimp,mathlib/module/Mathlib.Tactic.Linarith,mathlib/module/Mathlib.Tactic.Ring,mathlib/module/Mathlib.Algebra.Ring.GeomSum,mathlib/module/Mathlib.Topology.Order.Compact,mathlib/module/Mathlib.Analysis.SpecificLimits.Basic]
   utility: none
   digest: The minimum modulus of the normalized geometric sum on Altizio’s disk tends to 2π. -/

/- admission_basis: open-problem-resolution (#47682) -/

import D5.S3.Zeros.AltizioStrongDiskBound
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecificLimits.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Filter Topology
namespace D5.S3.Zeros.AltizioDiskLimit

private noncomputable def rad (t : ℝ) : ℝ := 1 + t^2 / (1 - 2*t^2)

private theorem radius_ge {t : ℝ} (ht : 0 < t) (hs : t < 1/2) : 1 ≤ rad t := by
  have hu : 0 < 1 - 2*t^2 := by nlinarith
  exact le_add_of_nonneg_right (by positivity)

private theorem inside {t : ℝ} (ht : 0 < t) (hs : t < 1/2) :
    rad t ^ 2 - 4 * rad t * Real.cos t + 3 ≤ 0 := by
  have hr : 0 ≤ rad t := zero_le_one.trans (radius_ge ht hs)
  have hu : 0 < 1 - 2*t^2 := by nlinarith
  have hid : (1-2*t^2)^2 * (rad t ^ 2 - 4*rad t*(1-t^2/2)+3) =
      (t^2)^2 * (4*t^2-1) := by
    unfold rad
    field_simp
    ring
  have h : rad t ^ 2 - 4*rad t*(1-t^2/2)+3 ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ (sq_pos_of_pos hu)
    rw [hid]
    exact mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by nlinarith)
  linarith only [h, mul_le_mul_of_nonneg_left
    (Real.one_sub_sq_div_two_le_cos (x := t)) hr]

private theorem height {t : ℝ} (ht : 0 < t) (hs : t < 1/2) :
    t*(1-t^2/6) ≤ rad t * Real.sin t := by
  have he : t*(1-t^2/6) ≤ Real.sin t := by linarith [Real.sin_ge_sub_cube ht.le]
  have hp : 0 ≤ t*(1-t^2/6) := mul_nonneg ht.le (by nlinarith)
  exact he.trans (le_mul_of_one_le_left (hp.trans he) (radius_ge ht hs))

private theorem radialGrowth (r : ℝ) (hr : 1 ≤ r) (n : ℕ) :
    r^n - 1 ≤ n * (r-1) * r^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hnr : 0 ≤ r := zero_le_one.trans hr
    have h := one_le_pow₀ hr (n := n+1)
    have k := mul_le_mul_of_nonneg_left ih hnr
    have j := mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hr)
    rw [pow_succ] at j ⊢
    push_cast
    linarith

private theorem radialBound {t A : ℝ} {n : ℕ} (ht : 0 < t) (hs : t < 1/2)
    (ha : n*t = A) (hv : 0 < 1-2*t^2-A*t) :
    rad t ^ n - 1 ≤ A*t/(1-2*t^2-A*t) := by
  have hu : 0 < 1-2*t^2 := by nlinarith
  have e : (n : ℝ) * (rad t-1) * (1-2*t^2) = A*t := by
    rw [← ha]
    unfold rad
    rw [add_sub_cancel_left, mul_assoc, div_mul_cancel₀ _ hu.ne']
    ring
  have k := mul_le_mul_of_nonneg_right (radialGrowth _ (radius_ge ht hs) n) hu.le
  apply (le_div_iff₀ hv).mpr
  linarith only [k, congrArg (fun x : ℝ => x * rad t ^ n) e]

private noncomputable def point (t : ℝ) : ℂ :=
  (rad t : ℂ) * Complex.exp (t * Complex.I)

private theorem point_norm {t : ℝ} (ht : 0 < t) (hs : t < 1/2) :
    ‖point t‖ = rad t := by
  rw [point, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (zero_le_one.trans (radius_ge ht hs))]

private theorem disk {t : ℝ} (ht : 0 < t) (hs : t < 1/2) : ‖point t - 2‖ ≤ 1 := by
  have hid (z : ℂ) : ‖z - 2‖ ^ 2 = ‖z‖ ^ 2 - 4 * z.re + 4 := by
    simp [Complex.sq_norm, Complex.normSq_apply]
    ring
  have hr : (point t).re = rad t * Real.cos t := by
    simp [point, Complex.mul_re, Complex.exp_ofReal_mul_I_re]
  have h := hid (point t)
  rw [point_norm ht hs, hr] at h
  nlinarith only [inside ht hs, h, sq_nonneg (‖point t - 2‖ - 1)]

private theorem distance {t : ℝ} (ht : 0 < t) (hs : t < 1/2) :
    t*(1-t^2/6) ≤ ‖point t - 1‖ := by
  apply (height ht hs).trans
  have h := (le_abs_self _).trans (Complex.abs_im_le_norm (point t - 1))
  simpa [point, Complex.mul_im, Complex.exp_ofReal_mul_I_im] using h

private theorem point_pow {t : ℝ} {n : ℕ} (h : n*t = 2*Real.pi) :
    point t ^ n = ((rad t ^ n : ℝ) : ℂ) := by
  have e : (n : ℂ) * (t : ℂ) = 2 * (Real.pi : ℂ) := by exact_mod_cast h
  rw [point, mul_pow, ← Complex.exp_nat_mul, ← mul_assoc, e,
    Complex.exp_two_pi_mul_I, mul_one, Complex.ofReal_pow]

private theorem upper {t : ℝ} {n : ℕ} (ht : 0 < t) (hs : t < 1/2)
    (ha : n*t = 2*Real.pi) (hv : 0 < 1-2*t^2-2*Real.pi*t) :
    ‖(∑ k ∈ Finset.range n, point t ^ k) / point t‖ ≤
      2*Real.pi/((1-2*t^2-2*Real.pi*t)*(1-t^2/6)) := by
  let S := ∑ k ∈ Finset.range n, point t ^ k
  have hS : ‖S‖ * ‖point t-1‖ = rad t ^ n - 1 := by
    rw [← norm_mul, show S*(point t-1) = point t^n-1 from geom_sum_mul _ _,
      point_pow ha, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (one_le_pow₀ (radius_ge ht hs)))]
  have he := mul_le_mul_of_nonneg_left (distance ht hs) (norm_nonneg S)
  rw [hS] at he
  have h := (le_div_iff₀ hv).mp (he.trans (radialBound ht hs ha hv))
  have hc : 0 < 1-t^2/6 := by nlinarith
  rw [norm_div, point_norm ht hs]
  apply le_trans (div_le_self (norm_nonneg S) (radius_ge ht hs))
  apply (le_div_iff₀ (mul_pos hv hc)).mpr
  apply le_of_mul_le_mul_left _ ht
  linarith only [h]

private theorem lower {n : ℕ} (hn : 0 < (n : ℝ)) {z : ℂ} (hz : ‖z-2‖ ≤ 1)
    {A : ℝ} (ha : 0 ≤ A) (h : A ≤ ‖∑ k ∈ Finset.range n, z^k‖) :
    A / (1 + 6 * (A/n)) ≤ ‖(∑ k ∈ Finset.range n, z^k) / z‖ := by
  have lo : 1 ≤ ‖z‖ := by
    have e := norm_sub_le z (z-2)
    rw [sub_sub_cancel, Complex.norm_ofNat] at e
    linarith
  have hi : ‖z‖ ≤ 3 := by
    have e := norm_add_le (z-2) 2
    rw [sub_add_cancel, Complex.norm_ofNat] at e
    linarith
  have hd : ‖z-1‖ ≤ 2 := by
    have e := norm_add_le (z-2) 1
    rw [show z-2+1 = z-1 by ring, norm_one] at e
    linarith
  let S := ∑ k ∈ Finset.range n, z^k
  have hr : 0 < ‖z‖ := by linarith
  rw [norm_div]
  by_cases he : A ≤ ‖S‖ / ‖z‖
  · exact le_trans (div_le_self ha (by linarith [div_nonneg ha hn.le])) he
  have hS : ‖S‖ ≤ A * ‖z‖ := ((div_lt_iff₀ hr).mp (lt_of_not_ge he)).le
  have hg : ‖z‖ ^ n - 1 ≤ ‖S‖ * ‖z-1‖ := by
    rw [← norm_mul, show S*(z-1) = z^n-1 from geom_sum_mul z n, ← norm_pow]
    simpa using norm_sub_norm_le (z^n) (1 : ℂ)
  have hb := one_add_mul_sub_le_pow (show -1 ≤ ‖z‖ by linarith) n
  have hr' : ‖z‖ ≤ 1 + 6 * (A/n) := by
    have hu : ‖S‖ * ‖z-1‖ ≤ A * 3 * 2 :=
      mul_le_mul (hS.trans (mul_le_mul_of_nonneg_left hi ha)) hd (norm_nonneg _) (by positivity)
    rw [← mul_div_assoc, add_comm, ← sub_le_iff_le_add, le_div_iff₀ hn]
    linarith
  exact (div_le_div_of_nonneg_left ha hr hr').trans (div_le_div_of_nonneg_right h hr.le)

private theorem bound {n : ℕ} (hn : 0 < n) (hl : 2*Real.pi ≤ n)
    {z : ℂ} (hz : ‖z-2‖ ≤ 1) :
    2*Real.pi/(1+6*(2*Real.pi/n)) ≤ ‖(∑ k ∈ Finset.range n, z^k)/z‖ := by
  have h := D5.S3.Zeros.AltizioStrongDiskBound.result n hn z hz
  rw [min_eq_right hl] at h
  exact lower (by exact_mod_cast hn) hz (by positivity) h
noncomputable def score (n : ℕ) (z : ℂ) := ‖(∑ k ∈ Finset.range n, z^k)/z‖
def region : Set ℂ := {z | ‖z-2‖ ≤ 1}
private theorem attains (n : ℕ) : ∃ m : ℝ, IsLeast (score n '' region) m := by
  have he : region = Metric.closedBall (2 : ℂ) 1 := by
    ext z
    simp [region, Metric.mem_closedBall, dist_eq_norm]
  have hc : IsCompact region := by rw [he]; exact isCompact_closedBall _ _
  have hd : region.Nonempty := ⟨2, by simp [region]⟩
  have hf : ContinuousOn (score n) region := by
    have hg : Continuous (fun z : ℂ => ∑ k ∈ Finset.range n, z^k) := by fun_prop
    apply (hg.continuousOn.div continuousOn_id ?_).norm
    intro z hz
    change ‖z-2‖ ≤ 1 at hz
    change z ≠ 0
    rintro rfl
    simp at hz
  obtain ⟨x,hx,hmin⟩ := hc.exists_isMinOn hd hf
  refine ⟨score n x, ⟨x,hx,rfl⟩, ?_⟩
  rintro _ ⟨y,hy,rfl⟩
  exact hmin hy
def claim : Prop :=
    ∃ m : ℕ → ℝ, (∀ n : ℕ, 0 < n → IsLeast (score n '' region) (m n)) ∧
      Tendsto m atTop (𝓝 (2*Real.pi))

/-- Altizio, Remark 4 on page 20. -/
theorem result : claim := by
  unfold claim
  choose m hm using attains
  refine ⟨m, fun n _ => hm n, ?_⟩
  let A := 2 * Real.pi
  let t : ℕ → ℝ := fun n => A/n
  have ht : Tendsto t atTop (𝓝 0) := tendsto_const_div_atTop_nhds_zero_nat A
  have hbig : ∀ᶠ n : ℕ in atTop, A ≤ (n : ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop A)
  have hl : Tendsto (fun n => A/(1+6*t n)) atTop (𝓝 A) := by
    have h : Tendsto (fun n => 1+6*t n) atTop (𝓝 1) := by
      simpa using (ht.const_mul 6).const_add 1
    have hc : Tendsto (fun _ : ℕ => A) atTop (𝓝 A) := tendsto_const_nhds
    simpa [Pi.div_def] using hc.div h one_ne_zero
  have hd : Tendsto (fun n => 1-2*t n^2-A*t n) atTop (𝓝 1) := by
    simpa using (((ht.pow 2).const_mul 2).const_sub 1).sub (ht.const_mul A)
  have he : Tendsto (fun n => 1-t n^2/6) atTop (𝓝 1) := by
    simpa using ((ht.pow 2).div_const 6).const_sub 1
  have hu : Tendsto (fun n => A/((1-2*t n^2-A*t n)*(1-t n^2/6))) atTop (𝓝 A) := by
    have hc : Tendsto (fun _ : ℕ => A) atTop (𝓝 A) := tendsto_const_nhds
    simpa [Pi.div_def] using hc.div (hd.mul he) (by norm_num)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  · filter_upwards [eventually_gt_atTop 0,hbig] with n hn hn'
    obtain ⟨z,hz,hzm⟩ := (hm n).1
    rw [← hzm]
    exact bound hn hn' hz
  · filter_upwards [eventually_gt_atTop 0,ht.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<1/2)),
      hd.eventually (lt_mem_nhds zero_lt_one)] with n hn hs hv
    have hp : 0 < t n := by unfold t A; positivity
    have ha : n*t n = 2*Real.pi := by
      unfold t A
      exact mul_div_cancel₀ _ (by positivity)
    exact (hm n).2 ⟨point (t n),disk hp hs,rfl⟩ |>.trans (upper hp hs ha hv)

end D5.S3.Zeros.AltizioDiskLimit
