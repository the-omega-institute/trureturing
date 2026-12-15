import Mathlib.Analysis.SpecificLimits.Normed
namespace NativeTransferUnique
open Finset
noncomputable section

theorem gap (c x y : ℝ) (hc : 0 < c) (hx : 0 < x) (hy : 0 < y) :
    0 ≤ c/y - c/x + c*(y-x)/x^2 ∧
    (c/y - c/x + c*(y-x)/x^2 = 0 → y = x) := by
  rw [show c/y - c/x + c*(y-x)/x^2 = c*(y-x)^2/(x^2*y) by field_simp; ring]
  refine ⟨by positivity,fun h => ?_⟩
  by_contra ne
  have t : 0 < (y-x)^2 := sq_pos_of_ne_zero (sub_ne_zero.mpr ne)
  exact (show 0 < c*(y-x)^2/(x^2*y) by positivity).ne' h

theorem strict (c x y : Fin 16 → ℝ)
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (support : 0 ≤ ∑ i, -(c i*(y i-x i)/x i^2))
    (different : x ≠ y) :
    (∑ i, c i / x i) < ∑ i, c i / y i := by
  let d := fun i => c i/y i - c i/x i + c i*(y i-x i)/x i^2
  have h (i) := gap _ _ _ (hc i) (hx i) (hy i)
  have pos : 0 < ∑ i, d i := by
    refine lt_of_le_of_ne (sum_nonneg fun i _ => (h i).1) ?_
    intro he
    apply different
    funext i
    have z := (sum_eq_zero_iff_of_nonneg (s := univ) (f := d)
      (fun j _ => (h j).1)).mp he.symm i (mem_univ i)
    exact ((h i).2 z).symm
  simp only [d,sum_add_distrib,sum_sub_distrib] at pos
  rw [sum_neg_distrib] at support
  linarith

theorem unique (c x y : Fin 16 → ℝ) (d u : Fin 4 → ℝ) (s a b A B : ℝ)
    (hc : ∀ i, 0 < c i) (hx : ∀ i, 0 < x i) (hy : ∀ i, 0 < y i)
    (hd : ∀ j, 0 < d j) (hu : ∀ j, 0 ≤ u j) (hs : 0 < s)
    (tangent : (∑ i, -(c i*(y i-x i)/x i^2)) = ∑ j, d j*u j)
    (face : (∀ j, u j = 0) →
      y 6 - x 6 = -s*(A-a)+(B-b) ∧ y 9 - x 9 = (A-a)+(B-b))
    (bound : (∑ i, c i / y i) ≤ ∑ i, c i / x i) :
    (∀ j, u j = 0) ∧ A = a ∧ B = b := by
  have pos (j) := mul_nonneg (hd j).le (hu j)
  have support : 0 ≤ ∑ i, -(c i*(y i-x i)/x i^2) := by
    rw [tangent]
    exact sum_nonneg fun j _ => pos j
  have eq : x = y := by
    by_contra ne
    exact bound.not_gt (strict c x y hc hx hy support ne)
  subst y
  simp only [sub_self,mul_zero,zero_div,neg_zero,sum_const_zero] at tangent
  have h (j) : u j = 0 := by
    have z := (sum_eq_zero_iff_of_nonneg (fun i _ => pos i)).mp tangent.symm j (mem_univ j)
    exact (mul_eq_zero.mp z).resolve_left (hd j).ne'
  obtain ⟨p,q⟩ := face h
  have e : (s+1)*(A-a) = 0 := by linarith
  have ha := (mul_eq_zero.mp e).resolve_left (by positivity : s+1 ≠ 0)
  exact ⟨h,sub_eq_zero.mp ha,by linarith⟩

#print axioms unique
#print axioms gap
#print axioms strict
end
end NativeTransferUnique
