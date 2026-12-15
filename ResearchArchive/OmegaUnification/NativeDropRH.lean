import NativeExpandingRH
namespace NativeDropRH
open NativeWords Real Filter
open scoped Topology
noncomputable section

def budget (C : ℝ) (i j : ℕ) :=
  squareError i ^ 2 - squareError j ^ 2 ≤
    (C*windowRate i)^2 - (C*windowRate j)^2

theorem trans (C : ℝ) (i j k : ℕ) (a : budget C i j) (b : budget C j k) :
    budget C i k := by
  unfold budget at *
  linarith

theorem recoverDrop (C : ℝ) (hc : 0 ≤ C)
    (h : ∀ᶠ i in atTop, ∃ j > i, budget C i j) : controlled squareError := by
  have t : Tendsto squareError atTop (𝓝 0) := by
    apply (square_converges ∅).congr'
    filter_upwards with n
    rw [square_identity ∅ n (by simp),sub_neg_eq_add]
    rfl
  obtain ⟨N,u⟩ := eventually_atTop.mp h
  refine ⟨C,hc,?_⟩
  filter_upwards [eventually_ge_atTop N] with i hi
  apply le_of_sq_le_sq _ (by unfold windowRate; positivity)
  rw [sq_abs]
  by_contra! a
  have reach (k : ℕ) : ∃ j ≥ i+k, budget C i j := by
    induction k with
    | zero => exact ⟨i,le_rfl,by unfold budget; simp⟩
    | succ k ih =>
      obtain ⟨j,hj,b⟩ := ih
      obtain ⟨m,hm,c⟩ := u j (by omega)
      exact ⟨m,by omega,trans C i j m b c⟩
  have e : (0:ℝ)^2 < squareError i^2 - (C*windowRate i)^2 := by linarith
  obtain ⟨K,v⟩ := eventually_atTop.mp ((t.pow 2).eventually (gt_mem_nhds e))
  obtain ⟨j,hj,b⟩ := reach K
  unfold budget at b
  have z : squareError j^2 < squareError i^2 - (C*windowRate i)^2 := v j (by omega)
  linarith [sq_nonneg (C*windowRate j)]

theorem criterion :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∃ j > i, budget C i j) ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨C,hC,h⟩
    have z := recoverDrop C hC h
    apply (readout_iff_rh ∅ (fun _ => 0)).mp
    exact (dyadic_criterion _ _).mpr (window_rate_of_square z)
  · intro rh
    obtain ⟨C,hC,h⟩ := square_rate rh
    refine ⟨2*C,by positivity,?_⟩
    filter_upwards [h,rate_contract,eventually_ge_atTop 1] with i a b hi
    refine ⟨2*i,by omega,?_⟩
    have c := pow_le_pow_left₀ (abs_nonneg _) a 2
    rw [sq_abs] at c
    have d := pow_le_pow_left₀ (by unfold windowRate; positivity)
      (mul_le_mul_of_nonneg_left b hC) 2
    unfold budget
    linarith [sq_nonneg (squareError (2*i)),sq_nonneg (C*windowRate i)]

#print axioms criterion
#print axioms recoverDrop
#print axioms trans
end
end NativeDropRH
