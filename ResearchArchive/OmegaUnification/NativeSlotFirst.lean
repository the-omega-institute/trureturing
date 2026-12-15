import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic
namespace NativeSlotFirst
open Real Finset
noncomputable section

def θ (k : ℕ) := k*π/9

theorem cancel (x : ℝ) (j : ℕ) (p : 0 < j) (q : j < 18) :
    ∑ k ∈ range 18, sin (x+j*θ k) = 0 := by
  let t := (j:ℝ)*π/18
  have r : 0 < t := by unfold t; positivity
  have s : t < π := by
    have u : (j:ℝ) < 18 := by exact_mod_cast q
    unfold t
    nlinarith [Real.pi_pos]
  let f := fun k : ℕ => cos (x+j*θ k-t)
  apply mul_left_cancel₀ (show 2*sin t ≠ 0 by have := sin_pos_of_pos_of_lt_pi r s; positivity)
  rw [mul_zero,mul_sum]
  have e (k : ℕ) : 2*sin t*sin (x+j*θ k) = f k - f (k+1) := by
    unfold f
    rw [show x+j*θ (k+1)-t = x+j*θ k+t by unfold t θ; push_cast; ring,
      cos_sub,cos_add (x+j*θ k) t]
    ring
  simp_rw [e]
  rw [sum_range_sub']
  unfold f
  rw [show x+j*θ 18-t = x+j*θ 0-t + j*(2*π) by unfold θ; push_cast; ring,
    cos_add_nat_mul_two_pi,sub_self]

theorem product (x a : ℝ) (j : ℕ) (p : 1 ≤ j) (q : j ≤ 6) :
    ∑ k ∈ range 18, sin (j*(x+θ k))*cos (a+θ k) =
      if j = 1 then 9*sin (x-a) else 0 := by
  have e (k : ℕ) : sin (j*(x+θ k))*cos (a+θ k) =
      (sin ((j*x+a)+(↑(j+1):ℝ)*θ k) + sin ((j*x-a)+(↑(j-1):ℝ)*θ k))/2 := by
    rw [Nat.cast_sub p]
    push_cast
    rw [show j*x+a+(j+1)*θ k = j*(x+θ k)+(a+θ k) by ring,
      show j*x-a+(j-1)*θ k = j*(x+θ k)-(a+θ k) by ring, sin_add,sin_sub]
    ring
  simp_rw [e]
  rw [← sum_div,sum_add_distrib,cancel _ _ (by omega) (by omega)]
  split
  · subst j
    norm_num
    ring
  · rw [cancel _ _ (by omega) (by omega)]
    norm_num

def signal (x : ℝ) := 2*(-sin x + sin (2*x)/2 - sin (3*x)/3 +
  sin (4*x)/4 - sin (5*x)/5) + sin (6*x)/6

def project (u : ℕ → ℝ) (a : ℝ) :=
  -(∑ k ∈ range 18, u k*cos (a+θ k))/18

theorem exactRead (x a : ℝ) :
    project (fun k => signal (x+θ k)) a = sin (x-a) := by
  have h1 := product x a 1 (by decide) (by decide)
  have h2 := product x a 2 (by decide) (by decide)
  have h3 := product x a 3 (by decide) (by decide)
  have h4 := product x a 4 (by decide) (by decide)
  have h5 := product x a 5 (by decide) (by decide)
  have h6 := product x a 6 (by decide) (by decide)
  norm_num at h1 h2 h3 h4 h5 h6
  unfold project signal
  simp only [add_mul,sub_mul,neg_mul,div_mul_eq_mul_div,mul_assoc,
    sum_add_distrib,sum_sub_distrib,sum_neg_distrib,← sum_div,← mul_sum]
  rw [h1,h2,h3,h4,h5,h6]
  ring

theorem stable (u v : ℕ → ℝ) (a : ℝ) :
    (project u a - project v a)^2 ≤
      (∑ k ∈ range 18, (u k-v k)^2) / 36 := by
  have c := cancel (2*a+π/2) 2 (by decide) (by decide)
  have e (k : ℕ) : sin (2*a+π/2+(↑(2:ℕ):ℝ)*θ k) =
      2*cos (a+θ k)^2-1 := by
    push_cast
    rw [show 2*a+π/2+2*θ k = 2*(a+θ k)+π/2 by ring,sin_add_pi_div_two,cos_two_mul]
  simp only [e,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at c
  have j : ∑ k ∈ range 18, cos (a+θ k)^2 = 9 := by norm_num at c; linarith
  have b := Finset.sum_mul_sq_le_sq_mul_sq (range 18) (fun k => u k-v k)
    (fun k => cos (a+θ k))
  rw [j] at b
  simp only [sub_mul,sum_sub_distrib] at b
  unfold project
  linarith

theorem joint (u v : ℕ → ℝ) :
    (project u 0 - project v 0)^2 + (project u (-(π/2)) - project v (-(π/2)))^2 ≤
      (∑ k ∈ range 18, (u k-v k)^2) / 36 := by
  let a := project u 0 - project v 0
  let b := project u (-(π/2)) - project v (-(π/2))
  have c := cancel (π/2) 2 (by decide) (by decide)
  have d := cancel 0 2 (by decide) (by decide)
  have e (k : ℕ) : sin (π/2+(↑(2:ℕ):ℝ)*θ k) = 2*cos (θ k)^2-1 := by
    push_cast
    rw [add_comm,sin_add_pi_div_two,cos_two_mul]
  simp only [e,sum_sub_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul] at c
  have j : ∑ k ∈ range 18, cos (θ k)^2 = 9 := by norm_num at c; linarith
  have l : ∑ k ∈ range 18, sin (θ k)^2 = 9 := by
    simp_rw [sin_sq]
    rw [sum_sub_distrib,j]
    norm_num
  have m : ∑ k ∈ range 18, sin (θ k)*cos (θ k) = 0 := by
    norm_num [sin_two_mul,mul_assoc,← mul_sum] at d
    linarith
  have x : ∑ k ∈ range 18, (u k-v k)*cos (θ k) = -18*a := by
    simp only [a,project,zero_add,sub_mul,sum_sub_distrib]
    ring
  have y : ∑ k ∈ range 18, (u k-v k)*sin (θ k) = -18*b := by
    simp only [b,project,cos_add,cos_neg,sin_neg,sin_pi_div_two,cos_pi_div_two,
      zero_mul,neg_mul,one_mul,zero_sub,neg_neg,sub_mul,sum_sub_distrib]
    ring
  have r (k : ℕ) : 0 ≤ (u k-v k)^2 + 4*a*((u k-v k)*cos (θ k)) +
      4*b*((u k-v k)*sin (θ k)) + 4*a^2*cos (θ k)^2 + 4*b^2*sin (θ k)^2 +
      8*a*b*(sin (θ k)*cos (θ k)) := by
    nlinarith only [sq_nonneg (u k-v k+2*a*cos (θ k)+2*b*sin (θ k))]
  have z := Finset.sum_nonneg (s := range 18) (fun k _ => r k)
  simp only [sum_add_distrib,← mul_sum,x,y,j,l,m] at z
  change a^2+b^2 ≤ _
  linarith

theorem power (z w : ℂ) (a : ‖z‖ = 1) (b : ‖w‖ = 1) (n : ℕ) :
    ‖z^n-w^n‖ ≤ n*‖z-w‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show z^(n+1)-w^(n+1) = (z^n-w^n)*z + w^n*(z-w) by ring]
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul,norm_mul,norm_pow,a,b,one_pow]
    push_cast
    linarith

def point (u : ℕ → ℝ) : ℂ := ⟨project u (-(π/2)),project u 0⟩

theorem circle (x : ℝ) : point (fun k => signal (x+θ k)) = Complex.exp (x*Complex.I) := by
  rw [Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
  apply Complex.ext <;> simp only [point,exactRead,sub_zero,sub_neg_eq_add,sin_add_pi_div_two,
    Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
    Complex.ofReal_im,Complex.I_re,Complex.I_im] <;> ring

theorem extend (f : ℂ → ℝ) (h : ∀ z w, |f z-f w| ≤ ‖z-w‖) :
    ∃ g : ℂ → ℝ, LipschitzWith 6 g ∧ ∀ z : ℂ, ‖z‖ = 1 → g z = f (z^6) := by
  have l : LipschitzOnWith 6 (fun z : ℂ => f (z^6)) {z | ‖z‖ = 1} := by
    apply LipschitzOnWith.of_dist_le_mul
    intro z hz w hw
    rw [Real.dist_eq,dist_eq_norm]
    exact (h _ _).trans (by simpa using power z w hz hw 6)
  obtain ⟨g,a,b⟩ := l.extend_real
  exact ⟨g,a,fun z hz => (b hz).symm⟩

theorem nonlinear :
    ∃ P Q : (ℕ → ℝ) → ℝ, (∀ x : ℝ, P (fun k => signal (x+θ k)) = sin (6*x) ∧
      Q (fun k => signal (x+θ k)) = cos (6*x)) ∧
    ∀ u v, (P u-P v)^2+(Q u-Q v)^2 ≤ 2 * ∑ k ∈ range 18, (u k-v k)^2 := by
  obtain ⟨p,hp,ep⟩ := extend Complex.im (fun z w => Complex.abs_im_le_norm (z-w))
  obtain ⟨q,hq,eq⟩ := extend Complex.re (fun z w => Complex.abs_re_le_norm (z-w))
  refine ⟨p ∘ point,q ∘ point,?_,?_⟩
  · intro x
    have a := Complex.norm_exp_ofReal_mul_I x
    simp only [Function.comp_apply,circle,ep _ a,eq _ a]
    rw [← Complex.exp_nat_mul,show (↑(6:ℕ):ℂ)*(x*Complex.I) = ↑(6*x:ℝ)*Complex.I by
      push_cast; ring,Complex.exp_mul_I,← Complex.ofReal_cos,← Complex.ofReal_sin]
    simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
      Complex.ofReal_re,Complex.ofReal_im,Complex.I_re,Complex.I_im]
    constructor <;> ring
  intro u v
  have b (f : ℂ → ℝ) (h : LipschitzWith 6 f) :
      (f (point u)-f (point v))^2 ≤ ∑ k ∈ range 18, (u k-v k)^2 := by
    have r := h.dist_le_mul (point u) (point v)
    rw [Real.dist_eq,dist_eq_norm] at r
    have w := pow_le_pow_left₀ (abs_nonneg _) r 2
    rw [sq_abs,mul_pow,Complex.sq_norm,Complex.normSq_apply] at w
    norm_num [point] at w
    unfold point
    nlinarith [joint u v]
  simp only [Function.comp_apply]
  linarith [b p hp,b q hq]

#print axioms nonlinear
#print axioms extend
#print axioms power
#print axioms circle
#print axioms joint
#print axioms stable
#print axioms exactRead
#print axioms cancel
#print axioms product
end
end NativeSlotFirst
