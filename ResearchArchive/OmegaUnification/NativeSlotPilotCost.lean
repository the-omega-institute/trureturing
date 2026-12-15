import NativeSlotPilot
namespace NativeSlotPilotCost
open Real Finset NativeSlotOffset NativeSlotFirst NativeSlotChord NativeSlotPilot
noncomputable section

theorem harmonic (x : ℝ) (n : ℕ) : sin (n*x)^2 ≤ (n:ℝ)^2*sin x^2 := by
  have h (k : ℕ) : |sin (k*x)| ≤ k*|sin x| := by
    induction k with
    | zero => simp
    | succ k ih =>
      push_cast
      rw [add_mul,one_mul,sin_add,add_mul,one_mul]
      apply (abs_add_le _ _).trans
      rw [abs_mul,abs_mul]
      exact add_le_add ((mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one x)).trans ih)
        (mul_le_of_le_one_left (abs_nonneg _) (abs_cos_le_one _))
  simpa only [sq_abs,mul_pow] using pow_le_pow_left₀ (abs_nonneg _) (h n) 2

theorem massBound (x : ℝ) : mass x ≤ 756*sin x^2 := by
  have a := harmonic x 2
  have b := harmonic x 3
  have c := harmonic x 4
  have d := harmonic x 5
  have e := harmonic x 6
  norm_num at a b c d e
  unfold mass
  linarith

theorem curve (x y : ℝ) :
    (∑ i, (data x i-data y i)^2) ≤
      189*‖Complex.exp (x*Complex.I)-Complex.exp (y*Complex.I)‖^2 := by
  let a := (x+y)/2
  let h := (x-y)/2
  have j : (∑ i, (data x i-data y i)^2) = mass h := by
    unfold data
    rw [Fin.sum_univ_eq_sum_range (fun k => (signal (x+θ k)-signal (y+θ k))^2) 18]
    have e (k : ℕ) : x+θ k = θ k+a+h := by unfold a h; ring
    have f (k : ℕ) : y+θ k = θ k+a-h := by unfold a h; ring
    simp_rw [e,f]
    exact distance a h
  rw [j,Complex.sq_norm,Complex.normSq_apply]
  simp [Complex.exp_re,Complex.exp_im]
  rw [show x = a+h by unfold a h; ring,show y = a-h by unfold a h; ring,
    sin_add,sin_sub,cos_add,cos_sub]
  nlinarith only [massBound h,congrArg (fun r : ℝ => r*sin h^2) (sin_sq_add_cos_sq a)]

theorem small (u : V) (x : ℝ) (h : energyAt u x ≤ 9/16) :
    energyAt u (phase u) ≤ 12 * energyAt u x := by
  let z := pilot u
  let w := Complex.exp (x*Complex.I)
  let v := Complex.exp (phase u*Complex.I)
  have a : ‖w‖ = 1 := by simp [w,Complex.norm_exp]
  have b : ‖v‖ = 1 := by simp [v,Complex.norm_exp]
  have j : (‖z‖ : ℂ)*v = z := Complex.norm_mul_exp_arg_mul_I z
  have e : ‖z-w‖^2 ≤ energyAt u x / 36 := estimate u x
  have l := (abs_le.mp (abs_norm_sub_norm_le z w)).1
  rw [a] at l
  have p : 7/8 ≤ ‖z‖ := by nlinarith
  have k : ‖z-w‖^2 = (‖z‖-1)^2+‖z‖*‖v-w‖^2 := by
    conv_lhs => rw [← j]
    have hv : v.re*v.re+v.im*v.im = 1 := by
      rw [← Complex.normSq_apply,← Complex.sq_norm,b]; norm_num
    have hw : w.re*w.re+w.im*w.im = 1 := by
      rw [← Complex.normSq_apply,← Complex.sq_norm,a]; norm_num
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    nlinarith only [congrArg (fun t => ‖z‖^2*t) hv,
      congrArg (fun t => ‖z‖*t) hv,congrArg (fun t => ‖z‖*t) hw,hw]
  have m : 189*‖v-w‖^2 ≤ 6*energyAt u x := by
    nlinarith [mul_le_mul_of_nonneg_right p (sq_nonneg ‖v-w‖),sq_nonneg (‖z‖-1)]
  have r := (curve (phase u) x).trans m
  have i (n : Fin 18) : (remove u n-data (phase u) n)^2 ≤
      7/2*(remove u n-data x n)^2 + 7/5*(data (phase u) n-data x n)^2 := by
    nlinarith [sq_nonneg (5*(remove u n-data x n)+2*(data (phase u) n-data x n))]
  have t := sum_le_sum (s := univ) (fun n _ => i n)
  rw [sum_add_distrib,← mul_sum,← mul_sum] at t
  unfold energyAt at *
  linarith [sum_nonneg (s := univ) (fun n _ => sq_nonneg (remove u n-data x n))]

theorem passes (u : V) (x : ℝ) (h : energyAt u x ≤ 7/40000) :
    energyAt u (phase u) ≤ 21/10000 := by
  linarith [small u x (by linarith)]

#print axioms passes
#print axioms small
#print axioms curve
#print axioms harmonic
#print axioms massBound
end
end NativeSlotPilotCost
