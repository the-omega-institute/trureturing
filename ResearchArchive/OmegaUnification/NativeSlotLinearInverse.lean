import NativeSlotStability
namespace NativeSlotLinearInverse
open Real NativeSlotTail NativeSlotProfileLimit NativeSlotFirstMinimum
open NativeSlotTwoScales NativeSlotStability
noncomputable section

theorem near (x y : ℝ) (hx : 0 ≤ x) (l : x < y) (hy : y ≤ π/4) :
    C/2*(y-x) ≤ profile x-profile y := by
  have cp : 0 < C := by unfold C; positivity
  have n : D (π/2) < 0 := by
    simp only [D,cos_pi_div_two,mul_zero,sub_zero]
    exact div_neg_of_neg_of_pos NativeSlotGlobal.negative pi_div_two_pos
  obtain ⟨u,hu,e⟩ := sec x y hx l
  have up := hx.trans_lt hu.1
  have r : u < π/2 := by linarith [hu.2,pi_pos]
  obtain ⟨t,ht,f⟩ := exists_hasDerivAt_eq_slope D (fun z => C*sin z/z) r
    (fun z hz => (second z (up.trans_le hz.1)).continuousAt.continuousWithinAt)
    (fun z hz => second z (up.trans hz.1))
  have tp := up.trans ht.1
  have s : C*(2/π) ≤ C*sin t/t := by
    rw [le_div_iff₀ tp,mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_sin tp.le ht.2.le) cp.le
  rw [f,le_div_iff₀ (sub_pos.mpr r)] at s
  have v : C/2 ≤ C*(2/π)*(π/2-u) := by
    rw [mul_assoc]
    conv_lhs => rw [div_eq_mul_inv]
    apply mul_le_mul_of_nonneg_left _ cp.le
    field_simp
    linarith [hu.2]
  have j : D u ≤ -(C/2) := by linarith
  rw [e,div_le_iff₀ (sub_pos.mpr l)] at j
  linarith

theorem linear (c : ℝ) (p : 0 < c) (q : c < 1) (x y ε δ : ℝ)
    (hx : x ∈ Set.Icc 0 π) (hy : y ∈ Set.Icc 0 π)
    (u : |profile y-profile x| ≤ ε) (v : |profile (c*y)-profile (c*x)| ≤ δ) :
    |y-x| ≤ max (4*π*ε) (32*π*(c*ε+δ)/(c*(1-c)^2)) := by
  wlog l : x ≤ y generalizing x y
  · rw [abs_sub_comm] at u v ⊢
    exact this y x hy hx u v (le_of_not_ge l)
  rw [abs_of_nonneg (sub_nonneg.mpr l)]
  have ep := (abs_nonneg _).trans u
  rcases l.eq_or_lt with r|r
  · rw [r,sub_self]
    exact le_max_of_le_left (by positivity)
  rcases le_total y (π/4) with s|s
  · apply le_max_of_le_left
    have a := (near x y hx.1 r s).trans (by
      rw [abs_sub_comm] at u
      exact (le_abs_self _).trans u : profile x-profile y ≤ ε)
    unfold C at a
    field_simp at a
    linarith
  apply le_max_of_le_right
  have j := lower c p q x y hx.1 hy.2 r
  unfold contrast at j
  rw [show c*profile y-profile (c*y)-(c*profile x-profile (c*x)) =
    c*(profile y-profile x)-(profile (c*y)-profile (c*x)) by ring] at j
  have w : K c/2*(π/4*(y-x)) ≤ c*ε+δ := by
    apply le_trans _ (j.trans (show _ ≤ c*ε+δ by
      linarith [mul_le_mul_of_nonneg_left (abs_le.mp u).2 p.le,(abs_le.mp v).1]))
    apply mul_le_mul_of_nonneg_left _ (half_pos (posK c p q)).le
    nlinarith [mul_le_mul_of_nonneg_right (show π/4 ≤ y+x by linarith [hx.1]) (sub_pos.mpr r).le]
  unfold K C at w
  have t := sub_pos.mpr q
  field_simp at w ⊢
  linarith

theorem inverseBound (c : ℝ) (p : 0 < c) (q : c < 1) (x y ε δ : ℝ)
    (hx : x ∈ Set.Icc 0 π) (hy : y ∈ Set.Icc 0 π)
    (u : |profile y-profile x| ≤ ε) (v : |profile (c*y)-profile (c*x)| ≤ δ) :
    |y-x| ≤ 32*π*(c*ε+δ)/(c*(1-c)^2) := by
  apply (linear c p q x y ε δ hx hy u v).trans
  apply max_le _ le_rfl
  have ep := (abs_nonneg _).trans u
  have dp := (abs_nonneg _).trans v
  have t := sub_pos.mpr q
  rw [le_div_iff₀ (by positivity)]
  have s : (1-c)^2 ≤ 1 := by nlinarith
  have w := mul_le_mul_of_nonneg_left s (show 0 ≤ 4*π*ε*c by positivity)
  linarith [show 0 ≤ π*δ by positivity,show 0 ≤ π*ε*c by positivity]

#print axioms inverseBound
#print axioms near
#print axioms linear
end
end NativeSlotLinearInverse
