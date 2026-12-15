import NativeGainRH
import NativeExpandingRH
namespace NativeCalibration
open NativeGainRH NativeExpandingRH NativeWords Real Filter
noncomputable section

theorem push (X Y : ℕ → ℝ) (b : ℝ) (hb : 0 < b)
    (h : ∀ᶠ i in atTop, ∀ j > i, Y i-Y j ≤ b*max (X i-X j) 0)
    (t : test X) : test Y := by
  obtain ⟨C,hC,c⟩ := t
  refine ⟨√b*C,by positivity,?_⟩
  filter_upwards [h,c,decreasing] with i u v d
  obtain ⟨j,hj,e⟩ := v
  refine ⟨j,hj,?_⟩
  have z := pow_le_pow_left₀ (by unfold windowRate; positivity)
    (mul_le_mul_of_nonneg_left (d j hj.le) hC) 2
  have m := max_le e (sub_nonneg.mpr z)
  rw [mul_assoc,mul_assoc (√b) C (windowRate j),mul_pow (√b),mul_pow (√b),sq_sqrt hb.le,
    ← mul_sub]
  exact (u j hj).trans (mul_le_mul_of_nonneg_left m hb.le)

theorem transport (X : ℕ → ℝ) (f : ℝ → ℝ) (S : Set ℝ) (a b : ℝ)
    (ha : 0 < a) (hb : 0 < b) (tail : ∀ᶠ i in atTop, X i ∈ S)
    (slopes : ∀ x ∈ S, ∀ y ∈ S, y ≤ x →
      a*(x-y) ≤ f x-f y ∧ f x-f y ≤ b*(x-y)) :
    test (fun i => f (X i)) ↔ test X := by
  obtain ⟨N,h⟩ := eventually_atTop.mp tail
  constructor
  · apply push _ _ a⁻¹ (by positivity)
    filter_upwards [eventually_ge_atTop N] with i hi
    intro j hj
    rw [← div_eq_inv_mul,le_div_iff₀ ha,mul_comm]
    rcases le_total (X j) (X i) with e|e
    · exact (slopes _ (h i hi) _ (h j (by omega)) e).1.trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonneg_of_nonpos ha.le (sub_nonpos.mpr e)).trans (le_max_right _ _)
  · apply push _ _ b hb
    filter_upwards [eventually_ge_atTop N] with i hi
    intro j hj
    rcases le_total (X j) (X i) with e|e
    · exact (slopes _ (h i hi) _ (h j (by omega)) e).2.trans
        (mul_le_mul_of_nonneg_left (le_max_left _ _) hb.le)
    · have u := (slopes _ (h j (by omega)) _ (h i hi) e).1
      have v := mul_nonneg ha.le (sub_nonneg.mpr e)
      exact le_trans (by linarith : f (X i) - f (X j) ≤ 0)
        (mul_nonneg hb.le (le_max_right _ _))

theorem kink (X : ℕ → ℝ) : test (fun i => 2*X i + |X i|) ↔ test X := by
  apply transport X (fun x => 2*x + |x|) Set.univ 1 3 (by norm_num) (by norm_num)
    (Eventually.of_forall fun _ => Set.mem_univ _)
  intro x _ y _ e
  have u := abs_sub_abs_le_abs_sub x y
  have v := abs_sub_abs_le_abs_sub y x
  rw [abs_of_nonneg (sub_nonneg.mpr e)] at u
  rw [abs_of_nonpos (sub_nonpos.mpr e)] at v
  constructor <;> linarith

#print axioms transport
#print axioms kink
end
end NativeCalibration
