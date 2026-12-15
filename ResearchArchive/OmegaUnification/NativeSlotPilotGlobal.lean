import NativeSlotPilotSix
namespace NativeSlotPilotGlobal
open Real Finset NativeSlotOffset NativeSlotFirst NativeSlotPilot NativeSlotPilotCost
open NativeSlotChord
open NativeSlotPilotSix (wave)
noncomputable section
def total (u : V) (y x : ℝ) :=
  ∑ i, (17*remove u i + 4*data y i - 21*data x i)^2

theorem projectMix (u : V) (y x : ℝ) :
    ‖17*pilot u + 4*wave y - 21*wave x‖^2 ≤ total u y x / 36 := by
  let f := fun k => signal (y+θ k)
  let g := fun k => signal (x+θ k)
  let a := fun k => 17*seq u k + 4*f k
  let b := fun k => 21*g k
  have e : point a = 17*pilot u + 4*wave y := by
    rw [wave,← circle]
    apply Complex.ext <;> simp [point,pilot,project,a,f,add_mul,mul_assoc,sum_add_distrib,← mul_sum] <;> ring
  have j : point b = 21*wave x := by
    rw [wave,← circle]
    apply Complex.ext <;> simp [point,project,b,g,mul_assoc,← mul_sum] <;> ring
  rw [← e,← j,Complex.sq_norm,Complex.normSq_apply,add_comm]
  have k := joint a b
  rw [← Fin.sum_univ_eq_sum_range (fun i => (a i-b i)^2) 18] at k
  simpa only [Complex.sub_re,Complex.sub_im,point,a,b,f,g,seq,dite_eq_left (Fin.isLt _),
    Fin.eta,data,total,pow_two] using k


theorem major (x r : ℝ) (hr : 0 ≤ r) :
    84*mass x ≤ 36*(289*(r-1)^2+84*(17*r+4)*sin x^2) := by
  let z := sin x^2
  have big (t : ℝ) : sin t^2 ≤ 1 := by nlinarith [sin_sq_add_cos_sq t,sq_nonneg (cos t)]
  by_cases h : z ≤ 1/6
  · have a : sin (2*x)^2 = 4*z*(1-z) := by
      rw [sin_two_mul,mul_pow,mul_pow,show cos x^2 = 1-sin x^2 by linarith [sin_sq_add_cos_sq x]]
      unfold z
      ring
    have b : sin (3*x)^2 = z*(3-4*z)^2 := by
      rw [sin_three_mul]
      unfold z
      ring
    have c : sin (4*x)^2 = 16*z*(1-z)*(1-2*z)^2 := by
      rw [show 4*x = 2*(2*x) by ring,sin_two_mul,mul_pow,mul_pow,a,show cos (2*x) = 1-2*sin x^2 by rw [cos_two_mul]; linarith [sin_sq_add_cos_sq x],← show z = sin x^2 from rfl]
      ring
    have d := harmonic x 5
    have e := harmonic x 6
    norm_num at d e
    have l : mass x ≤ 756*z-756*z^2 := by
      unfold mass
      rw [a,b,c]
      change sin (5*x)^2 ≤ 25*z at d
      change sin (6*x)^2 ≤ 36*z at e
      have f : sin x^2 = z := rfl
      linarith only [d,e,f,sq_nonneg z,sq_nonneg (z^2),
        mul_le_mul_of_nonneg_right h (sq_nonneg z)]
    change 84*mass x ≤ 36*(289*(r-1)^2+84*(17*r+4)*z)
    linarith only [l,sq_nonneg (17*(r-1)+42*z)]
  · have l : mass x ≤ 144*z+68 := by
      unfold mass z
      linarith only [big (2*x),big (3*x),big (4*x),big (5*x),big (6*x)]
    change 84*mass x ≤ 36*(289*(r-1)^2+84*(17*r+4)*z)
    linarith only [l,sq_nonneg (17*(r-1)+7),mul_le_mul_of_nonneg_left (le_of_not_ge h) hr]

theorem radial (r : ℝ) (v w : ℂ) (a : ‖v‖ = 1) (b : ‖w‖ = 1) :
    ‖17*((r:ℂ)*v)+4*v-21*w‖^2 =
      289*(r-1)^2 + 21*(17*r+4)*‖v-w‖^2 := by
  have hv : v.re*v.re+v.im*v.im = 1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,a]; norm_num
  have hw : w.re*w.re+w.im*w.im = 1 := by
    rw [← Complex.normSq_apply,← Complex.sq_norm,b]; norm_num
  simp [Complex.sq_norm,Complex.normSq_apply]
  linear_combination ((17*r+4)^2-21*(17*r+4))*hv + (441-21*(17*r+4))*hw

theorem compare (x y r : ℝ) (hr : 0 ≤ r) :
    84*(∑ i, (data x i-data y i)^2) ≤
    36*(289*(r-1)^2 + 21*(17*r+4)*‖wave x-wave y‖^2) := by
  let a := (x+y)/2
  let h := (x-y)/2
  have j : (∑ i, (data x i-data y i)^2) = mass h := by
    unfold data
    rw [Fin.sum_univ_eq_sum_range (fun k => (signal (x+θ k)-signal (y+θ k))^2) 18]
    have e (k : ℕ) : x+θ k = θ k+a+h := by unfold a h; ring
    have f (k : ℕ) : y+θ k = θ k+a-h := by unfold a h; ring
    simp_rw [e,f]
    exact distance a h
  have c : ‖wave x-wave y‖^2 = 4*sin h^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp [wave,Complex.exp_re,Complex.exp_im]
    rw [show x = a+h by unfold a h; ring,show y = a-h by unfold a h; ring,
      sin_add,sin_sub,cos_add,cos_sub]
    nlinarith only [congrArg (fun t : ℝ => t*sin h^2) (sin_sq_add_cos_sq a)]
  rw [j,c]
  linarith only [major h r hr]

theorem globalBound (u : V) (x : ℝ) :
    energyAt u (phase u) ≤ 21/4 * energyAt u x := by
  let z := pilot u
  let w := wave x
  let v := wave (phase u)
  have a : ‖w‖ = 1 := by simp [w,wave,Complex.norm_exp]
  have b : ‖v‖ = 1 := by simp [v,wave,Complex.norm_exp]
  have j : (‖z‖ : ℂ)*v = z := Complex.norm_mul_exp_arg_mul_I z
  have r := radial ‖z‖ v w b a
  rw [j] at r
  have m : ‖17*z+4*v-21*w‖^2 ≤ total u (phase u) x / 36 := projectMix u _ _
  rw [r] at m
  have c : 84*(∑ i, (data (phase u) i-data x i)^2) ≤
      36*(289*(‖z‖-1)^2+21*(17*‖z‖+4)*‖v-w‖^2) := compare _ _ _ (norm_nonneg _)
  have t (i : Fin 18) :
      (17*remove u i + 4*data (phase u) i - 21*data x i)^2 =
      357*(remove u i-data x i)^2 + 84*(data (phase u) i-data x i)^2 -
      68*(remove u i-data (phase u) i)^2 := by ring
  unfold total at m
  simp only [t,sum_sub_distrib,sum_add_distrib,← mul_sum] at m
  unfold energyAt
  linarith only [m,c]

theorem passes (u : V) (x : ℝ) (h : energyAt u x ≤ 1/2500) :
    energyAt u (phase u) ≤ 21/10000 := by
  linarith [globalBound u x]

#print axioms passes
#print axioms globalBound
#print axioms compare
#print axioms radial
#print axioms major
#print axioms projectMix
end
end NativeSlotPilotGlobal
