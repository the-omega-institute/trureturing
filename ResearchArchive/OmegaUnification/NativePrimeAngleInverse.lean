import NativePrimeAngleRH
namespace NativePrimeAngleInverse
open NativePrimeAngleRH Real
noncomputable section

theorem lower (x : ℝ) (h : 0 ≤ x) (u : x ≤ 1) : x/2 ≤ sin x := by
  have a : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
  linarith [mul_le_sin h (by linarith [pi_gt_three]),mul_le_mul_of_nonneg_right a h]

theorem gap (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1/2) :
    (y-x)^4 ≤ 4*(angle y-angle x) := by
  have a := lower (y+x) (by linarith) (by linarith)
  have b := lower (y-x) (by linarith) (by linarith)
  have p := mul_le_mul a b (by linarith) (by linarith)
  have e : sin (y+x)*sin (y-x) = sin y^2-sin x^2 := by
    rw [sin_add,sin_sub]
    linear_combination sin y^2 * sin_sq_add_cos_sq x - sin x^2 * sin_sq_add_cos_sq y
  rw [e] at p
  have d : (y-x)^2 ≤ 4*(sin y^2-sin x^2) := by
    linarith [mul_nonneg hx (sub_nonneg.mpr h)]
  have u : sin y^2 ≤ 1/4 := by
    have t := pow_le_pow_left₀ (abs_nonneg _) (abs_sin_le_abs.trans
      ((abs_of_nonneg (hx.trans h)).le.trans hy)) 2
    rw [sq_abs] at t
    linarith
  have poly (r s : ℝ) (hr : 0 ≤ r) (hs : r ≤ s) (hu : s ≤ 1/4) :
      4*(s-r)^2 ≤ 16*s^2*(1-s)-16*r^2*(1-r) := by
    have z : 0 ≤ s+r-s^2-s*r-r^2-(s-r)/4 := by
      nlinarith [mul_le_mul_of_nonneg_right hu (hr.trans hs),
        mul_le_mul_of_nonneg_right hu hr,mul_le_mul_of_nonneg_right (hs.trans hu) hr]
    linarith only [mul_nonneg (sub_nonneg.mpr hs) z]
  have g := poly (sin x^2) (sin y^2) (sq_nonneg _) (by linarith [sq_nonneg (y-x)]) u
  rw [exactAngle,exactAngle,show cos y^2 = 1-sin y^2 by linarith [sin_sq_add_cos_sq y],
    show cos x^2 = 1-sin x^2 by linarith [sin_sq_add_cos_sq x]]
  linarith only [g,pow_le_pow_left₀ (sq_nonneg _) d 2]

theorem evenAngle (x : ℝ) : angle |x| = angle x := by
  rcases le_total 0 x with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h,exactAngle,exactAngle,sin_neg,cos_neg]
    ring

theorem inverse (x y : ℝ) (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
    (|x|-|y|)^4 ≤ 4*|angle x-angle y| := by
  rcases le_total |x| |y| with h|h
  · have g := gap _ _ (abs_nonneg _) h hy
    rw [evenAngle,evenAngle] at g
    linarith [neg_le_abs (angle x-angle y)]
  · have g := gap _ _ (abs_nonneg _) h hx
    rw [evenAngle,evenAngle] at g
    linarith [le_abs_self (angle x-angle y)]

theorem same (x y : ℝ) (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
    angle x = angle y ↔ |x| = |y| := by
  constructor
  · intro e
    have h := inverse x y hx hy
    rw [e,sub_self,abs_zero,mul_zero] at h
    by_contra ne
    exact (show 0 < (|x|-|y|)^4 by
      exact pow_pos (abs_pos.mpr (sub_ne_zero.mpr ne)) 4 |>.trans_eq
        (by rw [show 4 = 2*2 by decide,pow_mul,sq_abs,pow_mul])).not_ge h
  · intro e
    rw [← evenAngle x,← evenAngle y,e]

theorem noCubic (C δ : ℝ) (hc : 0 < C) (hd : 0 < δ) :
    ∃ x : ℝ, 0 < x ∧ x < δ ∧ x ≤ 1/2 ∧ C*angle x < x^3 := by
  let x := min (δ/2) (min (1/2) (1/(32*C)))
  have xp : 0 < x := by unfold x; positivity
  have a : x ≤ δ/2 := min_le_left _ _
  have b : x ≤ min (1/2) (1/(32*C)) := min_le_right _ _
  have u := b.trans (min_le_left _ _)
  have v := (le_div_iff₀ (by positivity : 0 < 32*C)).mp (b.trans (min_le_right _ _))
  refine ⟨x,xp,by linarith,u,?_⟩
  have h := (small x (by rwa [abs_of_pos xp])).2
  rw [abs_of_pos xp] at h
  have p : 0 < x^3 := by positivity
  linarith only [p,mul_le_mul_of_nonneg_left h hc.le,mul_le_mul_of_nonneg_right v p.le]

#print axioms same
#print axioms noCubic
#print axioms inverse
end
end NativePrimeAngleInverse
