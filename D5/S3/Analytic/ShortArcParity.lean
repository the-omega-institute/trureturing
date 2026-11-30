/- GID: D5/S3/Analytic/ShortArcParity
   generality: G
   mirror-B: D5/B/S3/Analytic/ShortArcParity
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: separate both character parities in the finite short-arc rank bound -/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace D5.S3.Analytic.ShortArcParity

open Real
open scoped BigOperators

noncomputable def separator (t : ℝ) := 2 * sinc t - cos t

theorem separator_first {t : ℝ} (ht : 0 ≤ t) (hp : t ≤ π) : 1 ≤ separator t := by
  rcases ht.eq_or_lt with rfl | ht
  · norm_num [separator]
  rcases hp.eq_or_lt with rfl | hp
  · simp [separator, sinc_of_ne_zero pi_ne_zero]
  let x := t/2
  have hx : 0 < x := by dsimp [x]; linarith
  have hxp : x < π/2 := by dsimp [x]; linarith
  have hc := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hxp⟩
  have htan := le_tan hx.le hxp
  rw [tan_eq_sin_div_cos] at htan
  have hs := (le_div_iff₀ hc).mp htan
  have htx : t = 2*x := by dsimp [x]; ring
  unfold separator
  rw [sinc_of_ne_zero ht.ne',htx,sin_two_mul,cos_two_mul]
  have hx' : 0 < 2*x := by positivity
  have step : 1 + (2*cos x^2-1) ≤ 2*(2*sin x*cos x)/(2*x) := by
    apply (le_div_iff₀ hx').mpr
    nlinarith [mul_le_mul_of_nonneg_right hs hc.le]
  rw [mul_div_assoc] at step
  linarith

theorem separator_floor {t : ℝ} (ht : 0 ≤ t) (hc : t ≤ 11/2) : -1 < separator t := by
  by_cases h : t ≤ π
  · linarith [separator_first ht h]
  have hp : π < t := lt_of_not_ge h
  have ht' : 0 < t := pi_pos.trans hp
  let x := π-t/2
  have hpi := pi_gt_d2
  have hx : 0 < x := by dsimp [x]; linarith
  have hxp : x < π/2 := by dsimp [x]; linarith
  have hcos := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],hxp⟩
  have htan := le_tan hx.le hxp
  rw [tan_eq_sin_div_cos] at htan
  have hs := (le_div_iff₀ hcos).mp htan
  have htaux : 2 < (11/2:ℝ)*(π-11/4) := by linarith
  have htaux' : (11/2:ℝ)*(π-11/4) ≤ t*x := by
    dsimp [x]
    nlinarith [mul_nonneg (by linarith : 0 ≤ 11/2-t) (by linarith : 0 ≤ (11/2+t)/2-π)]
  have htan' : 2 * cos x < t*sin x := by
    nlinarith [mul_lt_mul_of_pos_right (htaux.trans_le htaux') hcos,
      mul_le_mul_of_nonneg_left hs ht'.le]
  have hsine : 0 < sin x := sin_pos_of_pos_of_lt_pi hx (by linarith [pi_pos])
  have htx : t = 2*(π-x) := by dsimp [x]; ring
  have sint : sin t = 2*sin x*(-cos x) := by
    conv_lhs => rw [htx,sin_two_mul,sin_pi_sub,cos_pi_sub]
  have cost : cos t = 2*cos x^2-1 := by
    conv_lhs => rw [htx,cos_two_mul,cos_pi_sub]
    ring
  unfold separator
  rw [sinc_of_ne_zero ht'.ne',sint,cost]
  have step : (2*cos x^2-1)-1 < 2*(2*sin x*(-cos x))/t := by
    apply (lt_div_iff₀ ht').mpr
    have id := sin_sq_add_cos_sq x
    nlinarith [mul_pos hsine (sub_pos.mpr htan'),congrArg (· * t) id]
  rw [mul_div_assoc] at step
  linarith

noncomputable def stationaryNumerator (x : ℝ) := sin x - x*cos x

private theorem stationary_deriv (x : ℝ) : HasDerivAt stationaryNumerator (x*sin x) x := by
  unfold stationaryNumerator
  have h := (hasDerivAt_sin x).sub ((hasDerivAt_id x).mul (hasDerivAt_cos x))
  convert h using 1 <;> first | rfl | (dsimp; ring)

theorem first_lobe {t : ℝ} (ht : 0 < t) (hp : t ≤ π) : cos t < sinc t := by
  have hm : StrictMonoOn stationaryNumerator (Set.Icc 0 π) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc ..) (by unfold stationaryNumerator; fun_prop)
    intro x hx
    rw [interior_Icc] at hx
    rw [(stationary_deriv x).deriv]
    exact mul_pos hx.1 (sin_pos_of_pos_of_lt_pi hx.1 hx.2)
  have ht' := hm (show 0 ∈ Set.Icc 0 π from ⟨le_rfl,pi_pos.le⟩) ⟨ht.le,hp⟩ ht
  simp [stationaryNumerator] at ht'
  rw [sinc_of_ne_zero ht.ne', lt_div_iff₀ ht]
  linarith [mul_comm t (cos t)]

/-- A stationary sinc point in the first negative lobe controls the preceding interval. -/
theorem before_stationary {z t : ℝ} (hz : π < z) (hz' : z < 2*π)
    (root : sin z = z*cos z) (ht : 0 < t) (ht' : t ≤ z) : cos t ≤ sinc t := by
  by_cases hp : t ≤ π
  · exact (first_lobe ht hp).le
  have hm : AntitoneOn stationaryNumerator (Set.Icc π z) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc ..) (by unfold stationaryNumerator; fun_prop)
      (by unfold stationaryNumerator; fun_prop)
    intro x hx
    rw [interior_Icc] at hx
    rw [(stationary_deriv x).deriv]
    apply mul_nonpos_of_nonneg_of_nonpos (by linarith [hx.1,pi_pos])
    have hpos := sin_pos_of_pos_of_lt_pi (by linarith [hx.1] : 0 < x-π)
      (by linarith [hx.2,hz'] : x-π < π)
    rw [sin_sub,sin_pi,cos_pi] at hpos
    linarith
  have h := hm ⟨le_of_not_ge hp,ht'⟩ ⟨hz.le,le_rfl⟩ ht'
  simp [stationaryNumerator,root] at h
  rw [sinc_of_ne_zero ht.ne',le_div_iff₀ ht]
  linarith [mul_comm t (cos t)]

private theorem two_terms {I : Type*} [Fintype I] (t : I → ℝ) {i j : I} (hne : i ≠ j) :
    t i^2 + t j^2 ≤ ∑ k, t k^2 := by
  classical
  have h := Finset.sum_le_sum_of_subset_of_nonneg
    (show ({i,j} : Finset I) ⊆ Finset.univ from Finset.subset_univ _)
    (fun (k : I) _ _ => sq_nonneg (t k))
  simpa [hne] using h

/-- The finite normalized-character moment constraints after evaluation at an interior zero.
The Boolean flag marks the even character index (odd representation dimension). -/
structure MomentConstraints {I : Type*} [Fintype I] (w t : I → ℝ) (evenIndex : I → Bool) : Prop where
  weight_pos : ∀ i, 0 < w i
  angle_pos : ∀ i, 0 < t i
  small : ∃ i, t i ≤ π
  odd_exists : ∃ i, evenIndex i = false
  central : 0 ≤ ∑ i, (if evenIndex i then w i else -w i)
  reflected : (∑ i, (if evenIndex i then 0 else w i * sinc (t i))) ≤ 0
  moment_sinc : (∑ i, w i * sinc (t i)) = 0
  moment_cos : (∑ i, w i * cos (t i)) = 0

theorem parity_separation {I : Type*} [Fintype I] {w t : I → ℝ} {evenIndex : I → Bool}
    (h : MomentConstraints w t evenIndex) (bound : ∀ i, t i ≤ 11/2) :
    (∃ i, evenIndex i = true ∧ π < t i) ∧ (∃ i, evenIndex i = false ∧ π ≤ t i) := by
  classical
  obtain ⟨k,hk⟩ := h.odd_exists
  constructor
  · by_contra! no
    let base := fun i => if evenIndex i then w i else -w i
    have sep (i : I) : base i ≤ w i * separator (t i) := by
      cases he : evenIndex i with
      | false =>
        simp [base,he]
        nlinarith [mul_lt_mul_of_pos_left (separator_floor (h.angle_pos i).le (bound i)) (h.weight_pos i)]
      | true =>
        simp [base,he]
        exact le_mul_of_one_le_right (h.weight_pos i).le (separator_first (h.angle_pos i).le (no i he))
    have strict : base k < w k * separator (t k) := by
      simp [base,hk]
      nlinarith [mul_lt_mul_of_pos_left (separator_floor (h.angle_pos k).le (bound k)) (h.weight_pos k)]
    have gap := Finset.sum_lt_sum (fun i _ => sep i) ⟨k,Finset.mem_univ _,strict⟩
    have val : (∑ i, w i * separator (t i)) = 0 := by
      simp only [separator,mul_sub,Finset.sum_sub_distrib]
      simp_rw [show ∀ i, w i * (2 * sinc (t i)) = 2 * (w i * sinc (t i)) from fun i => by ring]
      rw [← Finset.mul_sum,h.moment_sinc,h.moment_cos]
      ring
    rw [val] at gap
    exact (not_lt_of_ge h.central) gap
  · by_contra! no
    have pos (i : I) (hi : evenIndex i = false) : 0 < w i*sinc (t i) := by
      rw [sinc_of_ne_zero (h.angle_pos i).ne']
      exact mul_pos (h.weight_pos i) (div_pos (sin_pos_of_pos_of_lt_pi (h.angle_pos i) (no i hi))
        (h.angle_pos i))
    have g : 0 < ∑ i, (if evenIndex i then 0 else w i*sinc (t i)) := by
      apply Finset.sum_pos'
      · intro i _
        cases hi : evenIndex i with
        | false => exact (pos i hi).le
        | true => exact le_rfl
      · exact ⟨k, Finset.mem_univ _,by simpa [hk] using pos k hk⟩
    exact (not_lt_of_ge h.reflected) g

theorem above_stationary {I : Type*} [Fintype I] {w t : I → ℝ} {evenIndex : I → Bool}
    (h : MomentConstraints w t evenIndex) {z : ℝ} (hz : π < z) (hz' : z < 2*π)
    (root : sin z = z*cos z) : ∃ i, z < t i := by
  by_contra! no
  obtain ⟨k,hk⟩ := h.small
  have gap := Finset.sum_lt_sum
    (fun i (_ : i ∈ Finset.univ) =>
      mul_le_mul_of_nonneg_left (before_stationary hz hz' root (h.angle_pos i) (no i)) (h.weight_pos i).le)
    ⟨k,Finset.mem_univ _,mul_lt_mul_of_pos_left (first_lobe (h.angle_pos k) hk) (h.weight_pos k)⟩
  rw [h.moment_sinc,h.moment_cos] at gap
  exact (lt_irrefl _) gap

theorem scaled_cost {I : Type*} [Fintype I] {w t : I → ℝ} {evenIndex : I → Bool}
    (h : MomentConstraints w t evenIndex) {z : ℝ} (hz : π < z) (hz' : z < 2*π)
    (root : sin z = z*cos z) (cap : z^2+π^2 ≤ (11/2:ℝ)^2) :
    z^2+π^2 ≤ ∑ i, t i^2 := by
  by_contra! small
  have bound (i : I) : t i ≤ 11/2 := by
    have hi := Finset.single_le_sum (fun j _ => sq_nonneg (t j)) (Finset.mem_univ i)
    nlinarith
  obtain ⟨j,hj⟩ := above_stationary h hz hz' root
  obtain ⟨⟨e,he,hpe⟩,⟨o,ho,hpo⟩⟩ := parity_separation h bound
  have posz := pi_pos.trans hz
  cases hv : evenIndex j with
  | false =>
    have ne : j ≠ e := fun h => by simp [h,he] at hv
    nlinarith [two_terms t ne,sq_nonneg (t j-z),sq_nonneg (t e-π),
      mul_pos (sub_pos.mpr hj) (by linarith : 0 < t j + z),
      mul_nonneg (sub_nonneg.mpr hpe.le) (by linarith [pi_pos] : 0 ≤ t e + π)]
  | true =>
    have ne : j ≠ o := fun h => by simp [h,ho] at hv
    nlinarith [two_terms t ne,mul_pos (sub_pos.mpr hj) (by linarith : 0 < t j + z),
      mul_nonneg (sub_nonneg.mpr hpo) (by linarith [pi_pos] : 0 ≤ t o + π)]

theorem dimension_cost {I : Type*} [Fintype I] (d : I → ℕ) {α z : ℝ} {w : I → ℝ}
    {evenIndex : I → Bool} (h : MomentConstraints w (fun i => (d i : ℝ)*α) evenIndex)
    (hz : π < z) (hz' : z < 2*π) (root : sin z = z*cos z)
    (cap : z^2+π^2 ≤ (11/2:ℝ)^2) : z^2+π^2 ≤ α^2 * ∑ i, (d i : ℝ)^2 := by
  have hs := scaled_cost h hz hz' root cap
  rw [Finset.mul_sum]
  simpa only [mul_pow, mul_comm (α^2)] using hs


/-- The stationary equation in the first negative lobe implies the numerical cap. -/
theorem stationary_root_bound {z : ℝ} (hz : π < z) (hz' : z < 2*π) (hr : sin z = z*cos z) :
    z < 9/2 ∧ z^2+π^2 < (11/2:ℝ)^2 := by
  let y : ℝ := 3*π/2-9/2
  have hp := pi_lt_d4
  have hq := pi_gt_d2
  have hy : 0 ≤ y := by dsimp [y]; linarith
  have hy' : y < 213/1000 := by dsimp [y]; linarith
  have hs : sin y ≤ y := by
    have h := abs_sin_le_abs (x := y)
    rw [abs_of_nonneg hy] at h
    exact (le_abs_self _).trans h
  have hc := one_sub_sq_div_two_le_cos (x := y)
  have harg : (9/2:ℝ) = π + (π/2-y) := by dsimp [y]; ring
  have hc' : cos (9/2:ℝ) = -sin y := by
    rw [harg,cos_add,cos_pi,sin_pi,cos_sub,sin_pi_div_two,cos_pi_div_two]
    ring
  have hs' : sin (9/2:ℝ) = -cos y := by
    rw [harg,sin_add,cos_pi,sin_pi,sin_sub,sin_pi_div_two,cos_pi_div_two]
    ring
  have hd : z < 9/2 := by
    by_contra! hx
    have h := before_stationary hz hz' hr (by norm_num : 0 < (9/2:ℝ)) hx
    rw [sinc_of_ne_zero (by norm_num : (9/2:ℝ) ≠ 0),le_div_iff₀ (by norm_num),hc',hs'] at h
    nlinarith [mul_nonneg hy (sub_nonneg.mpr hy'.le)]
  refine ⟨hd,?_⟩
  nlinarith [mul_pos (sub_pos.mpr hd) (by linarith [pi_pos] : 0 < 9/2+z),
    mul_pos (sub_pos.mpr hp) (by linarith [pi_pos] : 0 < 3.1416+π)]

/-- Squared dimension cost from the first negative-lobe root, without a separate size estimate. -/
theorem sharp_dimension_cost {I : Type*} [Fintype I] (d : I → ℕ) {α z : ℝ} {w : I → ℝ}
    {evenIndex : I → Bool} (h : MomentConstraints w (fun i => (d i : ℝ)*α) evenIndex)
    (hz : π < z) (hz' : z < 2*π) (root : sin z = z*cos z) :
    z^2+π^2 ≤ α^2 * ∑ i, (d i : ℝ)^2 :=
  dimension_cost d h hz hz' root (stationary_root_bound hz hz' root).2.le

end D5.S3.Analytic.ShortArcParity
