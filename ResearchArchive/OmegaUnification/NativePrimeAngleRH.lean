import NativePrimeOrderRH
namespace NativePrimeAngleRH
open NativeWords NativeHopfOrderPeak NativeHopfPeak NativeHopfStability NativeGainRH Filter Real
noncomputable section

def angle (x : ℝ) :=
  let p := X (cos x) (sin x)
  let q := Y (cos x) (sin x)
  peak (axis 1 0) (axis 0 1) (p*q) (q*p)

theorem exactAngle (x : ℝ) : angle x = 16*sin x^4*cos x^2 := by
  have h := cos_sq_add_sin_sq x
  unfold angle
  dsimp only
  rw [aligned h h,max_self]
  ring

theorem small (x : ℝ) (hx : |x| ≤ 1/2) :
    |x|^4 ≤ 16*angle x ∧ angle x ≤ (2*|x|)^4 := by
  have u : |sin x| ≤ |x| := abs_sin_le_abs
  have l : |x| ≤ 2*|sin x| := by
    have h := Real.mul_le_sin (abs_nonneg x) (by linarith [pi_gt_three])
    have a : 1/2 ≤ 2/π := (le_div_iff₀ pi_pos).mpr (by linarith [pi_lt_four])
    have b := (mul_le_mul_of_nonneg_right a (abs_nonneg x)).trans h
    rcases le_total 0 x with e|e
    · rw [abs_of_nonneg e] at b ⊢
      linarith [le_abs_self (sin x)]
    · rw [abs_of_nonpos e,sin_neg] at b
      rw [abs_of_nonpos e]
      linarith [neg_le_abs (sin x)]
  have c := pow_le_pow_left₀ (abs_nonneg _) (u.trans hx) 2
  rw [sq_abs] at c
  have d := sin_sq_add_cos_sq x
  have f := pow_le_pow_left₀ (abs_nonneg _) l 4
  have g := pow_le_pow_left₀ (abs_nonneg _) u 4
  rw [mul_pow] at f
  have e : |sin x|^4 = sin x^4 := by rw [show 4 = 2*2 by decide,pow_mul,sq_abs,pow_mul]
  rw [e] at f g
  rw [exactAngle,mul_pow]
  have z : 0 ≤ sin x ^ 4 := by positivity
  constructor
  · linarith [mul_le_mul_of_nonneg_left (show 1/2 ≤ cos x^2 by linarith) z]
  · linarith [mul_le_mul_of_nonneg_left (show cos x^2 ≤ 1 by linarith [sq_nonneg (sin x)]) z]

theorem angleRH :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, angle (squareError n) ≤ (C*windowRate n)^4) ↔
    RiemannHypothesis := by
  have tail : ∀ᶠ n in atTop, |squareError n| ≤ 1/2 :=
    (vanishes.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/2))).mono
      (fun _ h => le_of_lt h)
  constructor
  · rintro ⟨C,hC,h⟩
    apply (readout_iff_rh ∅ (fun _ => 0)).mp
    apply (dyadic_criterion _ _).mpr
    apply window_rate_of_square
    refine ⟨2*C,by positivity,?_⟩
    filter_upwards [tail,h] with n a b
    by_contra! e
    have d := pow_lt_pow_left₀ e (by unfold windowRate; positivity) (by decide : 4 ≠ 0)
    rw [mul_assoc,mul_pow (2:ℝ)] at d
    linarith [(small _ a).1]
  · intro rh
    obtain ⟨C,hC,h⟩ := square_rate rh
    refine ⟨2*C,by positivity,?_⟩
    filter_upwards [tail,h] with n a b
    rw [mul_assoc]
    exact (small _ a).2.trans (pow_le_pow_left₀ (by positivity) (by linarith) 4)

#print axioms exactAngle
#print axioms small
#print axioms angleRH
end
end NativePrimeAngleRH
