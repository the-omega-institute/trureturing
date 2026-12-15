import NativeSlotStereo
namespace NativeSlotStereoGain
open NativeSlotStereo NativeSlotHorizontal
noncomputable section

def gap (x y u v : ℝ) := norm3 (out x y - out u v)

theorem chord (x y u v : ℝ) :
    gap x y u v = 4*((x-u)^2+(y-v)^2)/(den x y * den u v) := by
  have a := NativeSlotStereo.pos x y
  have b := NativeSlotStereo.pos u v
  simp only [gap,norm3,out,Prod.fst_sub,Prod.snd_sub]
  field_simp
  unfold den
  ring

def Bound (K : ℝ) := ∀ x y u v : ℝ, gap x y u v ≤ K*((x-u)^2+(y-v)^2)

theorem upper : Bound 4 := by
  intro x y u v
  rw [chord]
  have a (p q : ℝ) : 1 ≤ den p q := by unfold den; nlinarith [sq_nonneg p,sq_nonneg q]
  exact div_le_self (by positivity) (one_le_mul_of_one_le_of_one_le (a x y) (a u v))

theorem sharp : IsLeast {K : ℝ | Bound K} 4 := by
  refine ⟨upper,?_⟩
  intro K h
  by_contra! k
  let t := Real.sqrt ((4-K)/(|K|+1))
  have p : 0 < 4-K := sub_pos.mpr k
  have a : 0 < |K|+1 := by positivity
  have b : 0 < t := by unfold t; positivity
  have e : t^2*(|K|+1) = 4-K := by
    unfold t
    rw [Real.sq_sqrt (by positivity),div_mul_cancel₀ _ a.ne']
  have j := h t 0 0 0
  rw [chord] at j
  norm_num [den] at j
  have l := (div_le_iff₀ (by positivity)).mp j
  have m : K*(1+t^2) < 4 := by nlinarith [mul_le_mul_of_nonneg_right (le_abs_self K) (sq_nonneg t)]
  nlinarith [mul_lt_mul_of_pos_right m (sq_pos_of_pos b)]

theorem composite (f : (Fin 18 → ℝ) → ℂ)
    (s : ∀ u v, ‖f u-f v‖^2 ≤ 4/21 * ∑ i, (u i-v i)^2)
    (u v : Fin 18 → ℝ) :
    gap (f u).re (f u).im (f v).re (f v).im ≤ 16/21 * ∑ i, (u i-v i)^2 := by
  apply (upper _ _ _ _).trans
  have h := s u v
  rw [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im] at h
  linarith

#print axioms chord
#print axioms upper
#print axioms sharp
#print axioms composite
end
end NativeSlotStereoGain
