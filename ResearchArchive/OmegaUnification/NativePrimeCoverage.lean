import NativePrimeSchedule
namespace NativePrimeCoverage
open NativePrimeSchedule NativeWords Filter
noncomputable section

theorem robust (P : ℕ → Prop)
    (cover : ∀ᶠ k in atTop, ∃ i : Fin 64, P (64*k+i.val))
    (y : ℕ → ℝ) (r B : ℝ) (hr : 0 ≤ r) (lt : r < 1) (hb : 0 ≤ B)
    (noise : ∀ᶠ n in atTop, P n →
      |y n-squareError n| ≤ r*|squareError n| + B*windowRate n) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, P n → |y n| ≤ C*windowRate n) ↔
      RiemannHypothesis := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.1 cover
  have a (k : ℕ) : ∃ i : Fin 64, N ≤ k → P (64*k+i.val) := by
    by_cases b : N ≤ k
    · obtain ⟨i,t⟩ := hN k b
      exact ⟨i,fun _ => t⟩
    · exact ⟨0,fun e => (b e).elim⟩
  choose f u using a
  let σ := fun k => Equiv.swap (f k) 0
  constructor
  · rintro ⟨C,hC,t⟩
    apply (scheduleRH σ 0).mp
    have pos : 0 < 1-r := by linarith
    refine ⟨(C+B)/(1-r),by positivity,?_⟩
    filter_upwards [eventually_ge_atTop (64*N),noise,t] with n hn e b
    rintro ⟨k,h⟩
    simp only [hit,σ,Equiv.symm_swap,Equiv.swap_apply_right] at h
    have p : P n := h.symm ▸ u k (by omega)
    rw [div_mul_eq_mul_div,le_div_iff₀ pos]
    linarith [e p,b p,abs_sub_abs_le_abs_sub (squareError n) (y n),
      abs_sub_comm (squareError n) (y n)]
  · intro rh
    obtain ⟨C,hC,t⟩ := square_rate rh
    refine ⟨(1+r)*C+B,by positivity,?_⟩
    filter_upwards [noise,t] with n e b
    intro p
    linarith [e p,abs_sub_abs_le_abs_sub (y n) (squareError n),
      mul_le_mul_of_nonneg_left b hr]

#print axioms robust
end
end NativePrimeCoverage
