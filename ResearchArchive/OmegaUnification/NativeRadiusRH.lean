import NativeArcTolerance
namespace NativeRadiusRH
open NativeWords NativeArcTolerance NativeRotorTolerance NativePrimeSparse Real Filter
open scoped Topology
noncomputable section

theorem fromSquares (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ᶠ n in atTop, scale n (2*n) ≤ (C*windowRate n)^2) : RiemannHypothesis := by
  have t : Tendsto squareError atTop (𝓝 0) := by
    apply (square_converges ∅).congr'
    filter_upwards with n
    rw [square_identity ∅ n (by simp),sub_neg_eq_add]
    rfl
  have d : controlled (delta2 (fun n => |squareError n|)) := by
    refine ⟨C,hc,?_⟩
    filter_upwards [h] with n u
    apply le_of_sq_le_sq _ (by unfold windowRate; positivity)
    rw [sq_abs]
    unfold delta2
    apply le_trans _ u
    unfold scale
    dsimp only
    generalize squareError n = x
    generalize squareError (2*n) = y
    have a := abs_nonneg x
    have b := abs_nonneg y
    rcases le_total |x| |y| with e|e
    · nlinarith [neg_le_abs (x^2-y^2),sq_abs x,sq_abs y,mul_le_mul_of_nonneg_left e a]
    · nlinarith [le_abs_self (x^2-y^2),sq_abs x,sq_abs y,mul_le_mul_of_nonneg_left e b]
  have z : controlled squareError := by
    simpa [controlled] using NativeWords.recover _ (by simpa using t.abs) d
  apply (readout_iff_rh ∅ (fun _ => 0)).mp
  exact (dyadic_criterion _ _).mpr (window_rate_of_square z)

theorem radiusRH (s t : ℕ → Setup) (r : ℕ → ℕ) (hr : ∀ᶠ n in atTop, r n ≤ n) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      radius (s n) (t n) (r n) n (2*n) ≤ (C*windowRate n)^2) ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨C,hC,c⟩
    apply fromSquares (128*C) (by positivity)
    filter_upwards [c,eventually_ge_atTop 1] with n u hn
    have a := (tolerance (s n) (t n) (r n) n (2*n) hn (by omega)).1
    unfold spanSq at a
    linarith [le_max_left (scale n (2*n)) (scale (n+r n) (2*n+r n))]
  · intro rh
    obtain ⟨C,hC,c⟩ := square_rate rh
    obtain ⟨N,hN⟩ := eventually_atTop.mp c
    refine ⟨2*(π/256)*(8*C),by positivity,?_⟩
    filter_upwards [hr,rate_contract,eventually_ge_atTop (N+2)] with n u v hn
    have b (j : ℕ) (l : n ≤ j) (h : j ≤ 3*n) :
        squareError j ^ 2 ≤ (8*C*windowRate n)^2 := by
      rw [← sq_abs]
      apply pow_le_pow_left₀ (abs_nonneg _)
      have z := comparable (2*n) j (by omega) (by omega) (by omega)
      have nn : 0 ≤ windowRate n := by unfold windowRate; positivity
      apply (hN j (by omega)).trans
      rw [mul_comm 8 C,mul_assoc]
      exact mul_le_mul_of_nonneg_left (by linarith) hC
    have m (i j : ℕ) (li : n ≤ i) (ui : i ≤ 3*n) (lj : n ≤ j) (uj : j ≤ 3*n) :
        scale i j ≤ (8*C*windowRate n)^2 := by
      rw [scale,abs_le]
      constructor <;> linarith [b i li ui,b j lj uj,sq_nonneg (squareError i),sq_nonneg (squareError j)]
    have e : spanSq (r n) n (2*n) ≤ (8*C*windowRate n)^2 := by
      apply max_le <;> apply m <;> omega
    apply (tolerance (s n) (t n) (r n) n (2*n) (by omega) (by omega)).2.trans
    apply (mul_le_mul_of_nonneg_left e (by positivity : 0 ≤ 2*(π/256)^2)).trans
    nlinarith [sq_nonneg ((π/256)*(8*C*windowRate n))]

#print axioms fromSquares
#print axioms radiusRH
end
end NativeRadiusRH
