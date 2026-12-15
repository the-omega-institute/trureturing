import NativeSlotGain
import NativeSlotQuadrature
namespace NativeSlotAffine
open Real NativeSlotGain
noncomputable section
variable {N : ℕ}

def full (θ z : Fin N → ℝ) (x : ℝ) (i : Fin N) :=
  z i + (NativeSlotQuadrature.lower (x+θ i) + sin (6*(x+θ i))/6)

theorem average (θ z : Fin N → ℝ) (x : ℝ) :
    (∑ k ∈ Finset.range 6, full θ z (x+k*π/3)) =
      (6:ℝ) • sample θ z (sin (6*x)) (cos (6*x)) := by
  funext i
  simp only [Finset.sum_apply,full,Pi.smul_apply,smul_eq_mul]
  have e (k : ℕ) : x+k*π/3+θ i = x+θ i+k*π/3 := by ring
  simp_rw [e]
  rw [Finset.sum_add_distrib,NativeSlotQuadrature.extract]
  simp [sample,mul_add,sin_add]
  ring

theorem decode (θ z : Fin N → ℝ) (P : (Fin N → ℝ) →ₗ[ℝ] ℝ) (b : ℝ)
    (f : ℝ → ℝ) (h : ∀ x, P (full θ z x) + b = f (6*x))
    (period : ∀ t, ∀ k : ℕ, f (t+k*(2*π)) = f t) (t : ℝ) :
    P (sample θ z (sin t) (cos t)) + b = f t := by
  have r := congrArg P (average θ z (t/6))
  rw [map_sum,map_smul,smul_eq_mul,show 6*(t/6) = t by ring] at r
  have e (k : ℕ) : P (full θ z (t/6+k*π/3)) = f t - b := by
    rw [eq_sub_iff_add_eq,h,show 6*(t/6+k*π/3) = t+k*(2*π) by ring,period]
  simp only [e,Finset.sum_const,Finset.card_range,nsmul_eq_mul] at r
  norm_num at r
  linarith

theorem necessary (θ z : Fin N → ℝ) (P Q : (Fin N → ℝ) →ₗ[ℝ] ℝ)
    (u v K : ℝ) (exactFull : ∀ x, P (full θ z x)+u = sin (6*x) ∧
      Q (full θ z x)+v = cos (6*x))
    (g : Gain (fun a => P a+u) (fun a => Q a+v) K) : 72 ≤ K*N := by
  have h (t : ℝ) : P (sample θ z (sin t) (cos t))+u = sin t ∧
      Q (sample θ z (sin t) (cos t))+v = cos t :=
    ⟨decode θ z P u sin (fun x => (exactFull x).1) sin_add_nat_mul_two_pi t,
     decode θ z Q v cos (fun x => (exactFull x).2) cos_add_nat_mul_two_pi t⟩
  have a := g (sample θ z 1 0) (sample θ z (-1) 0)
  have b := g (sample θ z 0 1) (sample θ z 0 (-1))
  have a₁ := h (π/2)
  have a₂ := h (-(π/2))
  have b₁ := h 0
  have b₂ := h π
  simp only [sin_pi_div_two,cos_pi_div_two,sin_neg,cos_neg,sin_zero,cos_zero,sin_pi,cos_pi] at a₁ a₂ b₁ b₂
  dsimp only at a b
  rw [a₁.1,a₁.2,a₂.1,a₂.2] at a
  rw [b₁.1,b₁.2,b₂.1,b₂.2] at b
  have r := add_le_add a b
  rw [← mul_add,← Finset.sum_add_distrib] at r
  have t (s : Fin N) :
      (sample θ z 1 0 s - sample θ z (-1) 0 s)^2 +
      (sample θ z 0 1 s - sample θ z 0 (-1) s)^2 = 1/9 := by
    unfold sample
    linear_combination (sin_sq_add_cos_sq (6*θ s))/9
  simp only [t,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at r
  linarith


theorem eighteen (θ z : Fin 18 → ℝ) (P Q : (Fin 18 → ℝ) →ₗ[ℝ] ℝ)
    (u v K : ℝ) (h : ∀ x, P (full θ z x)+u = sin (6*x) ∧ Q (full θ z x)+v = cos (6*x))
    (g : Gain (fun a => P a+u) (fun a => Q a+v) K) : 4 ≤ K := by
  have r := necessary θ z P Q u v K h g
  norm_num at r
  linarith

#print axioms eighteen
#print axioms necessary
#print axioms average
#print axioms decode
end
end NativeSlotAffine
