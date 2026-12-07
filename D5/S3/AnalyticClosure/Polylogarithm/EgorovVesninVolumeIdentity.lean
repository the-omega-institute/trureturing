/- GID: D5/S3/AnalyticClosure/Polylogarithm/EgorovVesninVolumeIdentity
   generality: I
   mirror-B: D5/B/S3/AnalyticClosure/Polylogarithm/EgorovVesninVolumeIdentity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact agreement of the Lobachevsky expressions in Egorov–Vesnin equations (12) and (13). -/

import D5.S3.AnalyticClosure.Polylogarithm.LobachevskyFiveTerm

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped Interval
open Real

namespace EgorovVesnin

private noncomputable def s : ℂ := (√2 : ℝ) * Complex.I

private theorem s_sq : s^2 = -2 := by
  unfold s
  rw [mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num

private theorem s_re : s.re = 0 := by simp [s, Complex.mul_re]
private theorem s_im : s.im = √2 := by simp [s, Complex.mul_im]
private theorem s_im_pos : 0 < s.im := by rw [s_im]; positivity

private theorem star_s : star s = -s := by
  apply Complex.ext
  · change (starRingEnd ℂ s).re = _
    rw [Complex.conj_re, Complex.neg_re, s_re, neg_zero]
  · exact Complex.conj_im s

private noncomputable def a : ℂ := 1+s
private noncomputable def b : ℂ := 1-s
private noncomputable def t : ℂ := (-1-2*s)/3
private noncomputable def q : ℂ := (-2+s)/3

private theorem t_sq : t^2 = (-7+4*s)/9 := by
  unfold t
  ring_nf
  rw [s_sq]
  ring

private theorem t_cube : t^3 = (23+10*s)/27 := by
  rw [pow_succ, t_sq]
  unfold t
  ring_nf
  rw [s_sq]
  ring

private theorem t_fourth : t^4 = (17-56*s)/81 := by
  rw [pow_succ, t_cube]
  unfold t
  ring_nf
  rw [s_sq]
  ring

private theorem t_ne_real : t.im ≠ 0 := by
  simp [t, Complex.sub_im, Complex.mul_im, s_re, s_im]

private theorem t_cube_ne_real : (t^3).im ≠ 0 := by
  simp [t_cube, Complex.add_im, Complex.mul_im, s_re, s_im]

private theorem t_fourth_ne_real : (t^4).im ≠ 0 := by
  simp [t_fourth, Complex.sub_im, Complex.mul_im, s_re, s_im]

private theorem b_div_four_ne_real : (-b/4).im ≠ 0 := by
  simp [b, Complex.sub_im, s_im]

private theorem blochWigner_one_sub_inv (z : ℂ) : blochWigner (1-z⁻¹) = blochWigner z := by
  rw [blochWigner_one_sub, blochWigner_inv, neg_neg]

private theorem blochWigner_inv_one_sub (z : ℂ) : blochWigner (1-z)⁻¹ = blochWigner z := by
  rw [blochWigner_inv, blochWigner_one_sub, neg_neg]

private theorem first_substitution :
    blochWigner (-t) = blochWigner (-b) + blochWigner q := by
  have hprod : (-s)*(a/2) = 1-s/2 := by
    unfold a
    ring_nf
    rw [s_sq]
    ring
  have hden : 1-(-s)*(a/2) = s/2 := by rw [hprod]; ring
  have hs₀ : s ≠ 0 := complex_ne_zero_of_im_ne_zero s_im_pos.ne'
  have hR : (-s)*(1-a/2)/(1-(-s)*(a/2)) = -b := by
    rw [hden]
    unfold a b
    field_simp
    ring
  have hS : (a/2)*(1-(-s))/(1-(-s)*(a/2)) = 2+s/2 := by
    rw [hden]
    unfold a
    apply (div_eq_iff (div_ne_zero hs₀ (by norm_num))).mpr
    ring_nf
    rw [s_sq]
    ring
  have h₁ : 1-(-s)⁻¹ = 1-s/2 := by
    have hInv : (-s)⁻¹ = s/2 := by
      apply inv_eq_of_mul_eq_one_left
      linear_combination -s_sq/2
    rw [hInv]
  have h₂ : (1-(-t))⁻¹ = a/2 := by
    have he : (1-(-t))*(a/2) = 1 := by
      unfold a t
      ring_nf
      rw [s_sq]
      ring
    apply inv_eq_of_mul_eq_one_left
    rwa [mul_comm]
  have h₃ : (1-(2+s/2))⁻¹ = q := by
    have he : q*(1-(2+s/2)) = 1 := by
      unfold q
      ring_nf
      rw [s_sq]
      ring
    exact inv_eq_of_mul_eq_one_left he
  have e₁ := blochWigner_one_sub_inv (-s)
  have e₂ := blochWigner_inv_one_sub (-t)
  have e₃ := blochWigner_inv_one_sub (2+s/2)
  rw [h₁] at e₁
  rw [h₂] at e₂
  rw [h₃] at e₃
  have h := fiveTermResidual_eq_zero (-s) (a/2)
    (by simpa [Complex.neg_im] using s_im_pos.ne')
    (by simp [a, Complex.add_im, s_im])
    (by rw [hprod]; simp [Complex.sub_im, s_im])
    (by rw [hR]; simp [b, Complex.sub_im, s_im])
  unfold fiveTermResidual at h
  rw [hR, hS, hprod, e₁, e₂, ← e₃] at h
  linarith


private theorem second_substitution :
    blochWigner (t^2) + blochWigner (-b/4) = blochWigner (-t) := by
  let y : ℂ := (5-s)/9
  have hprod : (-a)*y = star (t^2) := by
    rw [t_sq]
    change (-a)*y = starRingEnd ℂ ((-7+4*s)/9)
    rw [map_div₀, map_add, map_mul, show starRingEnd ℂ s = -s from star_s]
    simp only [map_ofNat, map_neg]
    unfold a y
    ring_nf
    rw [s_sq]
    ring
  have hden : 1-(-a)*y = 4*(4+s)/9 := by
    rw [hprod, t_sq]
    change 1-starRingEnd ℂ ((-7+4*s)/9) = _
    rw [map_div₀, map_add, map_mul, show starRingEnd ℂ s = -s from star_s]
    simp only [map_ofNat, map_neg]
    ring
  have hd : 1-(-a)*y ≠ 0 := by
    rw [hden]
    apply complex_ne_zero_of_im_ne_zero
    simp [Complex.add_im, Complex.mul_im, s_re, s_im]
  have hR : (-a)*(1-y)/(1-(-a)*y) = -a/4 := by
    apply (div_eq_iff hd).mpr
    rw [hden]
    unfold y
    ring
  have hS : y*(1-(-a))/(1-(-a)*y) = 3/4 := by
    apply (div_eq_iff hd).mpr
    rw [hden]
    unfold y a
    ring_nf
    rw [s_sq]
    ring
  have hyInv : y⁻¹ = (5+s)/3 := by
    apply inv_eq_of_mul_eq_one_left
    unfold y
    ring_nf
    rw [s_sq]
    ring
  have hyQ : 1-y⁻¹ = star q := by
    rw [hyInv]
    change _ = starRingEnd ℂ ((-2+s)/3)
    rw [map_div₀, map_add, show starRingEnd ℂ s = -s from star_s]
    simp only [map_ofNat, map_neg]
    ring
  have hconjA : -a = star (-b) := by
    change -a = starRingEnd ℂ (-b)
    unfold a b
    rw [map_neg, map_sub, map_one, show starRingEnd ℂ s = -s from star_s, sub_neg_eq_add]
  have hconjA₄ : -a/4 = star (-b/4) := by
    change -a/4 = starRingEnd ℂ (-b/4)
    rw [map_div₀, map_ofNat, ← show -a = starRingEnd ℂ (-b) from hconjA]
  have hq := blochWigner_one_sub_inv y
  rw [hyQ, blochWigner_conj] at hq
  have h := fiveTermResidual_eq_zero (-a) y
    (by simp [a, Complex.add_im, s_im])
    (by simp [y, Complex.sub_im, s_im])
    (by
      rw [hprod, t_sq]
      change (starRingEnd ℂ ((-7+4*s)/9)).im ≠ 0
      rw [Complex.conj_im]
      simp [Complex.add_im, Complex.mul_im, s_re, s_im])
    (by rw [hR]; simp [a, Complex.add_im, s_im])
  unfold fiveTermResidual at h
  rw [hR, hS, hprod, hconjA₄, hconjA, blochWigner_conj, blochWigner_conj,
    blochWigner_conj, ← hq,
    show (3/4 : ℂ) = ((3/4 : ℝ) : ℂ) by norm_num, blochWigner_ofReal] at h
  linarith [first_substitution]

private theorem third_substitution :
    blochWigner t + blochWigner (t^3) - blochWigner (t^4) = 2*blochWigner (-b/4) := by
  have hd : 1-t*t^3 ≠ 0 := by
    rw [← pow_succ' t 3]
    apply complex_ne_zero_of_im_ne_zero
    simpa only [Complex.sub_im, Complex.one_im, zero_sub, neg_ne_zero] using t_fourth_ne_real
  have hR : t*(1-t^3)/(1-t*t^3) = -b/4 := by
    apply (div_eq_iff hd).mpr
    rw [← pow_succ' t 3, t_cube, t_fourth]
    unfold t b
    ring_nf
    rw [s_sq]
    ring
  have hS : t^3*(1-t)/(1-t*t^3) = 1+a/4 := by
    apply (div_eq_iff hd).mpr
    rw [← pow_succ' t 3, t_cube, t_fourth]
    unfold t a
    ring_nf
    rw [s_sq]
    ring
  have hstar : (-a/4) = star (-b/4) := by
    change _ = starRingEnd ℂ (-b/4)
    unfold a b
    rw [map_div₀, map_neg, map_sub, map_one, map_ofNat,
      show starRingEnd ℂ s = -s from star_s, sub_neg_eq_add]
  have hr : blochWigner (1+a/4) = blochWigner (-b/4) := by
    rw [show 1+a/4 = 1-(-a/4) by ring, blochWigner_one_sub, hstar, blochWigner_conj, neg_neg]
  have h := fiveTermResidual_eq_zero t (t^3) t_ne_real t_cube_ne_real
    (by rw [← pow_succ' t 3]; exact t_fourth_ne_real)
    (by rw [hR]; exact b_div_four_ne_real)
  unfold fiveTermResidual at h
  rw [hR, hS, ← pow_succ' t 3, hr] at h
  linarith


/-- The principal angle in the Löbell formula, specialized to n = 6. -/
noncomputable def theta : ℝ := π/2 - arccos (1/√3)

/-- The angle in the ideal cuboctahedron formula. -/
noncomputable def phi : ℝ := arctan (√2)

private theorem phi_eq_arccos : phi = arccos (1/√3) := by
  unfold phi
  rw [Real.arctan_eq_arccos (by positivity), Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  norm_num [one_div]

private theorem phi_eq : phi = π/2-theta := by rw [phi_eq_arccos, theta]; ring

private theorem circlePoint_theta : circlePoint (2*theta) = -t := by
  have h₃ : 0 < √(3:ℝ) := by positivity
  have h₂ : 0 < √(2:ℝ) := by positivity
  have hs₃ : (√(3:ℝ))^2 = 3 := Real.sq_sqrt (by norm_num)
  have hs₂ : (√(2:ℝ))^2 = 2 := Real.sq_sqrt (by norm_num)
  have hlim : 1/√(3:ℝ) ≤ 1 := (div_le_iff₀ h₃).mpr (by nlinarith)
  have hnonneg : (0:ℝ) ≤ 1/√3 := by positivity
  have hcos : cos (arccos (1/√3)) = 1/√3 := cos_arccos (by linarith) hlim
  have hsin : sin (arccos (1/√3)) = √2/√3 := by
    rw [sin_arccos, ← Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2)]
    congr 1
    field_simp
    nlinarith
  have hθsin : sin theta = 1/√3 := by rw [theta, sin_pi_div_two_sub, hcos]
  have hθcos : cos theta = √2/√3 := by rw [theta, cos_pi_div_two_sub, hsin]
  apply Complex.ext
  · rw [circlePoint_re, cos_two_mul, hθcos, t, Complex.neg_re]
    simp [Complex.sub_re, Complex.mul_re, s_re]
    field_simp
    nlinarith
  · rw [circlePoint_im, sin_two_mul, hθsin, hθcos, t, Complex.neg_im]
    simp [Complex.sub_im, Complex.mul_im, s_re, s_im]
    field_simp
    nlinarith

private theorem circlePoint_pi : circlePoint π = -1 := by
  apply Complex.ext
  · simp [circlePoint_re]
  · simp [circlePoint_im]

private theorem circlePoint_nsmul (x : ℝ) (n : ℕ) :
    circlePoint (n*x) = (circlePoint x)^n := by
  induction n with
  | zero => simp [circlePoint]
  | succ n ih =>
    rw [Nat.cast_succ, add_mul, one_mul, circlePoint_add, ih, pow_succ]

private theorem lobachevsky_four_value_identity :
    -3*lobachevsky theta + 5/2*lobachevsky (2*theta) - lobachevsky (4*theta) +
      lobachevsky (3*theta+π/2) = 0 := by
  have hA : blochWigner (-t) = 2*lobachevsky theta := by
    rw [← circlePoint_theta, blochWigner_circlePoint]
  have hB : blochWigner (t^2) = 2*lobachevsky (2*theta) := by
    rw [← neg_sq t, ← circlePoint_theta, ← show circlePoint (2*(2*theta)) = _ from
      circlePoint_nsmul (2*theta) 2, blochWigner_circlePoint]
  have hC : blochWigner (t^4) = 2*lobachevsky (4*theta) := by
    rw [← show (-t)^4 = t^4 by ring, ← circlePoint_theta]
    have hc : circlePoint (2*(4*theta)) = (circlePoint (2*theta))^4 := by
      rw [show 2*(4*theta) = (4:ℕ)*(2*theta) by push_cast; ring]
      exact circlePoint_nsmul _ _
    rw [← hc, blochWigner_circlePoint]
  have hT : blochWigner (t^3) = 2*lobachevsky (3*theta+π/2) := by
    have hc : circlePoint (2*(3*theta+π/2)) = t^3 := by
      rw [show 2*(3*theta+π/2) = (3:ℕ)*(2*theta) + π by push_cast; ring,
        circlePoint_add, circlePoint_nsmul, circlePoint_theta, circlePoint_pi]
      ring
    rw [← hc, blochWigner_circlePoint]
  have hN : blochWigner t = 2*lobachevsky (theta+π/2) := by
    have hc : circlePoint (2*(theta+π/2)) = t := by
      rw [show 2*(theta+π/2) = 2*theta+π by ring, circlePoint_add, circlePoint_theta,
        circlePoint_pi]
      ring
    rw [← hc, blochWigner_circlePoint]
  linarith [lobachevsky_duplication theta, second_substitution, third_substitution]

/-- The left side of Egorov–Vesnin Eq. (12). -/
noncomputable def equation12Left : ℝ :=
  3*(2*lobachevsky theta + lobachevsky (theta+π/6) +
    lobachevsky (theta-π/6) + lobachevsky (π/2-2*theta))

/-- The left side of Egorov–Vesnin Eq. (13). -/
noncomputable def equation13Left : ℝ :=
  4*lobachevsky (π/2-phi) + 8*lobachevsky phi - 3*lobachevsky (2*phi) +
    lobachevsky (4*phi)/2

/-- The common right side of Eqs. (12) and (13). -/
noncomputable def antiprismExpression : ℝ := 8*lobachevsky (3*π/8) + 8*lobachevsky (π/8)

private theorem lobachevsky_pi_div_two_sub (x : ℝ) :
    lobachevsky (π/2-x) = lobachevsky x - lobachevsky (2*x)/2 := by
  rw [show π/2-x = -(x+π/2)+π by ring, lobachevsky_periodic, lobachevsky_neg]
  linarith [lobachevsky_duplication x]

/-- The two left-hand sides of Egorov–Vesnin Eqs. (12) and (13) agree exactly. -/
theorem equation12Left_eq_equation13Left : equation12Left = equation13Left := by
  have htrip := lobachevsky_triplication (theta-π/6)
  rw [show 3*(theta-π/6) = (3*theta+π/2)-π by ring, lobachevsky_sub_pi,
    show (theta-π/6)+π/3 = theta+π/6 by ring,
    show (theta-π/6)+2*π/3 = theta+π/2 by ring] at htrip
  have hdouble : lobachevsky (2*phi) = -lobachevsky (2*theta) := by
    rw [phi_eq, show 2*(π/2-theta) = -(2*theta)+π by ring, lobachevsky_periodic,
      lobachevsky_neg]
  have hquad : lobachevsky (4*phi) = -lobachevsky (4*theta) := by
    rw [phi_eq, show 4*(π/2-theta) = -(4*theta)+2*π by ring, lobachevsky_periodic_two_pi,
      lobachevsky_neg]
  unfold equation12Left equation13Left
  rw [hdouble, hquad, phi_eq, show π/2-(π/2-theta) = theta by ring,
    lobachevsky_pi_div_two_sub theta, lobachevsky_pi_div_two_sub (2*theta),
    show 2*(2*theta) = 4*theta by ring]
  linarith [lobachevsky_duplication theta, lobachevsky_four_value_identity]

-- Exact application to the source equation, with Eq. (13) as the sole premise.
example (h13 : equation13Left = antiprismExpression) : equation12Left = antiprismExpression :=
  equation12Left_eq_equation13Left.trans h13

end EgorovVesnin
