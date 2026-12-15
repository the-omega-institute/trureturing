import NativeSlotTwoScales
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
namespace NativeSlotStability
open Real NativeSlotTail NativeSlotProfileLimit NativeSlotProfileODE NativeSlotFirstMinimum
open NativeSlotTwoScales
noncomputable section

def K (c : ℝ) := c*C*(1-c)^2/(2*π)

theorem posK (c : ℝ) (p : 0 < c) (q : c < 1) : 0 < K c := by
  unfold K C
  have := sub_pos.mpr q
  positivity

theorem gap (c t : ℝ) (p : 0 < c) (q : c < 1) (h : 0 < t) (r : t ≤ π) :
    K c*t ≤ c*D t-D (c*t)*c := by
  let m := (c*t+t)/2
  have ct := mul_pos p h
  have a := mul_lt_of_lt_one_left h q
  have l : c*t < m := by unfold m; linarith
  have b : m < t := by unfold m; linarith
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope D (fun x => C*sin x/x) l
    (fun x hx => (second x (ct.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx => second x (ct.trans hx.1))
  have up := ct.trans hu.1
  have s : (1-c)/π*u ≤ sin u := by
    rcases le_total u (π/2) with v|v
    · apply le_trans _ (mul_le_sin up.le v)
      gcongr
      linarith
    have w := mul_le_sin (sub_nonneg.mpr (hu.2.trans b |>.le.trans r))
      (show π-u ≤ π/2 by linarith)
    rw [sin_pi_sub] at w
    apply le_trans _ w
    have z := hu.2
    unfold m at z
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left r p.le,mul_le_mul_of_nonneg_left
      (show u ≤ π by linarith) (sub_pos.mpr q).le]
  have cp : 0 < C := by unfold C; positivity
  have j : C*((1-c)/π) ≤ C*sin u/u := by
    rw [le_div_iff₀ up,mul_assoc]
    exact mul_le_mul_of_nonneg_left s cp.le
  rw [e,le_div_iff₀ (sub_pos.mpr l)] at j
  have d := rising m t (ct.trans l) b r
  unfold K
  unfold m at j
  convert mul_le_mul_of_nonneg_left (j.trans (sub_le_sub d.le le_rfl)) p.le using 1 <;> ring
theorem lower (c : ℝ) (p : 0 < c) (q : c < 1) (x y : ℝ)
    (hx : 0 ≤ x) (hy : y ≤ π) (l : x < y) :
    K c/2*(y^2-x^2) ≤ contrast c y-contrast c x := by
  let f (t : ℝ) := contrast c t - K c/2*t^2
  have cont : Continuous profile := NativeSlotProfileLimit.continuous
  have der (t : ℝ) (ht : t ∈ Set.Ioo x y) :
      HasDerivAt f (c*D t-D (c*t)*c-K c*t) t := by
    have tp := hx.trans_lt ht.1
    have h := (((ode t tp).const_mul c).sub
      ((ode (c*t) (mul_pos p tp)).comp t ((hasDerivAt_id' t).const_mul c))).sub
      (((hasDerivAt_id' t).pow 2).const_mul (K c/2))
    convert h using 1
    · rfl
    unfold D
    ring
  obtain ⟨u,hu,e⟩ := exists_hasDerivAt_eq_slope f
    (fun t => c*D t-D (c*t)*c-K c*t) l (by unfold f contrast; fun_prop) der
  have v := sub_nonneg.mpr (gap c u p q (hx.trans_lt hu.1) (hu.2.le.trans hy))
  rw [e,le_div_iff₀ (sub_pos.mpr l)] at v
  unfold f at v
  linarith

theorem stability (c : ℝ) (p : 0 < c) (q : c < 1) (x y : ℝ)
    (hx : x ∈ Set.Icc 0 π) (hy : y ∈ Set.Icc 0 π) :
    K c/2*(y-x)^2 ≤ |contrast c y-contrast c x| := by
  wlog l : x ≤ y generalizing x y
  · rw [abs_sub_comm,sub_sq_comm]
    exact this y x hy hx (le_of_not_ge l)
  rcases l.eq_or_lt with h|h
  · simp [h]
  apply le_trans _ ((lower c p q x y hx.1 hy.2 h).trans (le_abs_self _))
  apply mul_le_mul_of_nonneg_left _ (half_pos (posK c p q)).le
  nlinarith [mul_nonneg hx.1 (sub_pos.mpr h).le]

theorem noise (c : ℝ) (p : 0 < c) (q : c < 1) (x y ε δ : ℝ)
    (hx : x ∈ Set.Icc 0 π) (hy : y ∈ Set.Icc 0 π)
    (u : |profile y-profile x| ≤ ε) (v : |profile (c*y)-profile (c*x)| ≤ δ) :
    (y-x)^2 ≤ 2*(c*ε+δ)/K c := by
  have w := stability c p q x y hx hy
  unfold contrast at w
  rw [show c*profile y-profile (c*y)-(c*profile x-profile (c*x)) =
    c*(profile y-profile x)-(profile (c*y)-profile (c*x)) by ring] at w
  have a := w.trans (abs_sub _ _)
  rw [abs_mul,abs_of_pos p] at a
  rw [le_div_iff₀ (posK c p q)]
  linarith [mul_le_mul_of_nonneg_left u p.le]

#print axioms noise
#print axioms stability
#print axioms posK
end
end NativeSlotStability
