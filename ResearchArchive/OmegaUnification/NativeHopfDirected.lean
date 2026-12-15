import NativeHopfEchoMinimax
namespace NativeHopfDirected
open NativeHopfEchoMinimax NativeHopfEcho NativeWords Filter Real
noncomputable section

def phase (x : ℝ) : ℂ := ⟨cos (π*x/128), sin (π*x/128)⟩

theorem unit (x : ℝ) : ‖phase x‖ = 1 := by
  have h : ‖phase x‖ ^ 2 = 1 := by
    rw [Complex.sq_norm,Complex.normSq_apply]
    simp only [phase]
    nlinarith [sin_sq_add_cos_sq (π*x/128)]
  nlinarith [norm_nonneg (phase x)]

theorem add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  unfold phase
  rw [show π*(x+y)/128 = π*x/128+π*y/128 by ring,cos_add,sin_add]
  apply Complex.ext <;> simp
  ring

theorem distance (x : ℝ) : ‖phase x-1‖ = √2 * chord x := by
  have p : 0 ≤ 1-echo x 0 0 := sub_nonneg.mpr (cos_le_one _)
  have h : ‖phase x-1‖ ^ 2 = (√2 * chord x)^2 := by
    rw [Complex.sq_norm,Complex.normSq_apply,mul_pow,chord,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),sq_sqrt p]
    simp [phase,echo]
    nlinarith [sin_sq_add_cos_sq (π*x/128)]
  exact (sq_eq_sq₀ (norm_nonneg _) (by unfold chord; positivity)).mp h

def estimate (a b : ℂ) := ‖a^2-b‖ / √2

theorem clean (x e : ℝ) : estimate (phase (x+e)) (phase (x+2*e)) = chord x := by
  have h : phase (x+e)^2 - phase (x+2*e) = phase (x+2*e)*(phase x-1) := by
    rw [show 2*e = e+e by ring,add,add,add]
    ring
  rw [estimate,h,norm_mul,unit,one_mul,distance]
  field_simp

def accurate (D : ℂ → ℂ → ℝ) (ε R : ℝ) :=
  ∀ x e : ℝ, ∀ a b : ℂ, ‖a-phase (x+e)‖ ≤ ε → ‖b-phase (x+2*e)‖ ≤ ε →
    |D a b - chord x| ≤ R

theorem upper (ε : ℝ) (h : ε ≤ 1) : accurate estimate ε (4*ε/√2) := by
  intro x e a b ha hb
  let u := phase (x+e)
  let v := phase (x+2*e)
  have p : ‖a+u‖ ≤ 3 := by
    have t := norm_add_le (a-u) u
    rw [sub_add_cancel,show ‖u‖ = 1 from unit _] at t
    change ‖a-u‖ ≤ ε at ha
    linarith [norm_add_le a u,show ‖u‖ = 1 from unit _]
  have k : ‖(a^2-b)-(u^2-v)‖ ≤ 4*ε := by
    rw [show (a^2-b)-(u^2-v) = (a-u)*(a+u)-(b-v) by ring]
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    have r := mul_le_mul ha p (norm_nonneg _) ((norm_nonneg _).trans ha)
    change ‖a-u‖*‖a+u‖ ≤ ε*3 at r
    change ‖b-v‖ ≤ ε at hb
    linarith
  rw [← clean x e,estimate,estimate,← sub_div,abs_div,abs_of_nonneg (sqrt_nonneg _)]
  exact div_le_div_of_nonneg_right ((abs_norm_sub_norm_le _ _).trans k) (sqrt_nonneg _)

theorem lower (D : ℂ → ℂ → ℝ) (ε R : ℝ) (p : 0 ≤ ε) (h : ε ≤ 1)
    (a : accurate D ε R) : ε ≤ 2*√2*R := by
  let x := 128*arccos (1-ε^2/2)/π
  have t : echo x 0 0 = 1-ε^2/2 := by
    simp only [echo,zero_mul,add_zero]
    rw [show π*x/128 = arccos (1-ε^2/2) by unfold x; field_simp,
      cos_arccos (by nlinarith) (by nlinarith)]
  have k : √2 * chord x = ε := by
    apply (sq_eq_sq₀ (by unfold chord; positivity) p).mp
    rw [mul_pow,chord,t,sq_sqrt (by norm_num : (0:ℝ) ≤ 2),
      sq_sqrt (by nlinarith : 0 ≤ 1-(1-ε^2/2))]
    ring
  have b : ‖(1:ℂ)-phase x‖ ≤ ε := by rw [norm_sub_rev,distance,k]
  have z : phase 0 = 1 := by apply Complex.ext <;> simp [phase]
  have u := a 0 0 1 1 (by simpa [z] using p) (by simpa [z] using p)
  have v := a x 0 1 1 (by simpa using b) (by simpa using b)
  simp [chord,echo] at u
  have y : chord x ≤ 2*R := by linarith [abs_le.mp u,abs_le.mp v]
  linarith [mul_le_mul_of_nonneg_left y (sqrt_nonneg 2)]

theorem rate (ε : ℕ → ℝ) (h : ∀ᶠ n in atTop, 0 ≤ ε n ∧ ε n ≤ 1) :
    (∃ D : ℕ → ℂ → ℂ → ℝ, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      accurate (D n) (ε n) (C*windowRate n)) ↔ controlled ε := by
  constructor
  · rintro ⟨D,C,hC,b⟩
    refine ⟨2*√2*C,by positivity,?_⟩
    filter_upwards [h,b] with n p a
    rw [abs_of_nonneg p.1,mul_assoc (2*√2)]
    exact lower _ _ _ p.1 p.2 a
  · rintro ⟨C,hC,b⟩
    refine ⟨fun _ => estimate,4*C/√2,by positivity,?_⟩
    filter_upwards [h,b] with n p a
    intro x e u v hu hv
    apply (upper _ p.2 x e u v hu hv).trans
    rw [div_mul_eq_mul_div,mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ((le_abs_self _).trans a) (by norm_num)) (sqrt_nonneg _)

#print axioms rate
#print axioms lower
#print axioms clean
#print axioms upper
end
end NativeHopfDirected
