import NativeSlotStereoGain
namespace NativeSlotRadialGain
open NativeSlotStereo NativeSlotStereoGain
noncomputable section

def distSq (z w : ℂ) := gap z.re z.im w.re w.im
def BoundAt (r K : ℝ) := ∀ z w : ℂ, r ≤ ‖z‖ → r ≤ ‖w‖ →
  distSq z w ≤ K * ‖z-w‖^2

theorem formula (z w : ℂ) :
    distSq z w = 4/((1+‖z‖^2)*(1+‖w‖^2))*‖z-w‖^2 := by
  rw [distSq,chord]
  simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,den]
  ring

theorem upperAt (r : ℝ) (p : 0 ≤ r) : BoundAt r (4/(1+r^2)^2) := by
  intro z w a b
  rw [formula]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
  rw [sq (1+r^2)]
  exact mul_le_mul (by gcongr) (by gcongr) (by positivity) (by positivity)

theorem sharp (r : ℝ) (p : 0 < r) :
    IsLeast {K | BoundAt r K} (4/(1+r^2)^2) := by
  refine ⟨upperAt r p.le,?_⟩
  intro K h
  have a : ‖(r:ℂ)‖ = r := by rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
  have b : ‖-(r:ℂ)‖ = r := by rw [norm_neg,a]
  have j := h _ _ a.ge b.ge
  rw [formula,a,b,← sq] at j
  apply le_of_mul_le_mul_right j
  apply sq_pos_of_ne_zero
  apply norm_ne_zero_iff.mpr
  intro e
  have l := congrArg Complex.re e
  simp at l
  linarith

theorem certificate (f : (Fin 18 → ℝ) → ℂ)
    (h : ∀ u v, ‖f u-f v‖^2 ≤ 4/21 * ∑ i, (u i-v i)^2)
    (u v : Fin 18 → ℝ) (K : ℝ)
    (check : 16 ≤ 21*K*((1+‖f u‖^2)*(1+‖f v‖^2))) :
    distSq (f u) (f v) ≤ K * ∑ i, (u i-v i)^2 := by
  rw [formula]
  apply le_trans (mul_le_mul_of_nonneg_left (h u v) (by positivity))
  rw [← mul_assoc,div_mul_eq_mul_div]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  apply (div_le_iff₀ (by positivity)).mpr
  linarith
#print axioms formula
#print axioms upperAt
#print axioms sharp
#print axioms certificate
end
end NativeSlotRadialGain
