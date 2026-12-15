import NativeSlotTracking
import NativeSlotHopfIntrinsic
namespace NativeSlotPrimeHopf
open Real Filter NativeSlotLocalGap NativeSlotHopfLoop NativeSlotHopfComplex
open NativeSlotHopfIntrinsic NativeSlotTracking NativeSlotProfileLimit
open scoped Topology
noncomputable section

def lift (φ t : ℝ) : H := ⟨cos t,0,sin t*cos φ,sin t*sin φ⟩

theorem unitLift (φ t : ℝ) : dot (lift φ t) (lift φ t) = 1 := by
  simp only [dot,lift]
  linear_combination sin t ^ 2 * sin_sq_add_cos_sq φ + sin_sq_add_cos_sq t

theorem imageLift (φ t : ℝ) : hopf (lift φ t) =
    (cos (2*t), sin (2*t)*sin φ, -sin (2*t)*cos φ) := by
  simp only [hopf,lift,sin_two_mul,cos_two_mul]
  refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> dsimp
  · linear_combination -(sin t ^ 2) * sin_sq_add_cos_sq φ - sin_sq_add_cos_sq t
  · ring
  · ring

theorem chord (φ s t : ℝ) :
    gap (hopf (lift φ s)) (hopf (lift φ t)) = |sin (s-t)| := by
  rw [imageLift,imageLift]
  unfold gap
  dsimp
  have e : (cos (2*s)-cos (2*t))^2 + (sin (2*s)*sin φ-sin (2*t)*sin φ)^2 +
      (-sin (2*s)*cos φ - -sin (2*t)*cos φ)^2 = (2*sin (s-t))^2 := by
    have r : cos (2*s-2*t) = 1-2*sin (s-t)^2 := by
      rw [← mul_sub,cos_two_mul]
      linarith [sin_sq_add_cos_sq (s-t)]
    rw [cos_sub] at r
    linear_combination (sin (2*s)-sin (2*t))^2 * sin_sq_add_cos_sq φ +
      sin_sq_add_cos_sq (2*s) + sin_sq_add_cos_sq (2*t) - 2*r
  rw [e,Real.sqrt_sq_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  ring

def gainAt (φ b a : ℕ → ℝ) (m : ℕ) (z : ℝ) :=
  recoverC (hopf ∘ (fun k => lift (φ k) (b k + a k*z))) m

theorem bound (φ b a : ℕ → ℝ) (m : ℕ) (z w : ℝ) :
    ‖gainAt φ b a m z - gainAt φ b a m w‖ ≤
      (∑ k ∈ Finset.range (m+1), |a k|)*|z-w| := by
  apply (intrinsic _ _ (fun k => unitLift _ _) (fun k => unitLift _ _) m).trans
  unfold total
  rw [Finset.sum_mul]
  apply Finset.sum_le_sum
  intro k _
  rw [chord,show b k + a k*z - (b k + a k*w) = a k*(z-w) by ring,← abs_mul]
  exact abs_sin_le_abs

theorem bridge (rh : RiemannHypothesis) (h T y : ℕ → ℝ) (d : ℝ)
    (p : 0 < d) (b : ∀ n, 0 < h n) (c : ∀ n, 0 < y n) (ht : Tendsto T atTop atTop)
    (hh : Tendsto (fun n => h n*T n/log (T n)) atTop (𝓝 d))
    (hy : Tendsto (fun n => y n*T n/log (T n)) atTop (𝓝 0))
    (φ u a : ℕ → ℕ → ℝ) (m : ℕ → ℕ) (C : ℝ)
    (budget : ∀ n, (∑ k ∈ Finset.range (m n+1), |a n k|) ≤ C) :
    Tendsto (fun n => gainAt (φ n) (u n) (a n) (m n) (error h T y n) -
      gainAt (φ n) (u n) (a n) (m n) (profile (y n*T n)/(9*d))) atTop (𝓝 0) := by
  have r := ((tracking rh h T y d p b c ht hh hy).abs).const_mul C
  rw [abs_zero,mul_zero] at r
  exact squeeze_zero_norm (fun n => (bound _ _ _ _ _ _).trans
    (mul_le_mul_of_nonneg_right (budget n) (abs_nonneg _))) r

def second (t : ℝ) (k : ℕ) := if k = 0 then (0:ℝ) else t

theorem probe (u a z : ℝ) :
    gainAt (fun _ => 0) (second u) (second a) 1 z = ((cos (u+a*z)^2 : ℝ) : ℂ) := by
  unfold gainAt
  rw [NativeSlotHopfComplex.recover _ (fun k => unitLift _ _)]
  apply Complex.ext <;> simp only [Complex.ofReal_re,Complex.ofReal_im] <;> simp [NativeSlotHopfDefect.amp,NativeSlotHopfDefect.link,
    NativeSlotHorizontal.J,dot,lift,second]
  ring

theorem detect (z w ε : ℝ) (p : 0 < ε) (h : ε ≤ |z-w|) :
    ∃ u a : ℝ, |a| ≤ 1 ∧
      ‖gainAt (fun _ => 0) (second u) (second a) 1 z -
        gainAt (fun _ => 0) (second u) (second a) 1 w‖ = sin ε ^ 2 := by
  let a := ε/(z-w)
  have nz := abs_pos.mp (p.trans_le h)
  refine ⟨-a*w,a,?_,?_⟩
  · unfold a
    rw [abs_div,abs_of_pos p]
    exact (div_le_one (p.trans_le h)).mpr h
  rw [probe,probe,show -a*w+a*z = ε by
    rw [show -a*w+a*z = a*(z-w) by ring]
    exact div_mul_cancel₀ _ nz, show -a*w+a*w = 0 by ring,cos_zero,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
    show cos ε ^ 2 - 1^2 = -(sin ε ^ 2) by linarith [sin_sq_add_cos_sq ε],
    abs_neg,abs_of_nonneg (sq_nonneg _)]

#print axioms detect
#print axioms chord
#print axioms bound
#print axioms bridge
end
end NativeSlotPrimeHopf
