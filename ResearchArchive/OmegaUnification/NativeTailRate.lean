import NativeCalibrationLimit
import NativeExpandingRH
namespace NativeTailRate
open NativeWords NativeCalibrationLimit NativeExpandingRH Real Filter
open scoped Topology
noncomputable section

def check (Y : ℕ → ℝ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, ∀ j ≥ 2*i,
    |Y i-Y j| ≤ (C*windowRate i)^2 - (C*windowRate j)^2

theorem exactRate (Y : ℕ → ℝ) : check Y ↔
    ∃ d C : ℝ, Tendsto Y atTop (𝓝 d) ∧ 0 ≤ C ∧
      ∀ᶠ i in atTop, |Y i-d| ≤ (C*windowRate i)^2 := by
  constructor
  · rintro ⟨C,hC,c⟩
    have u : Tendsto (fun i => (C*windowRate i)^2) atTop (𝓝 0) := by
      simpa using (decay.const_mul C).pow 2
    have cy : CauchySeq Y := by
      rw [Metric.cauchySeq_iff]
      intro ε he
      obtain ⟨N,h⟩ := eventually_atTop.mp (c.and (u.eventually (gt_mem_nhds (half_pos he))))
      refine ⟨N,fun i hi j hj => ?_⟩
      let k := 2*(i+j)
      have b (n : ℕ) (hn : N ≤ n) (l : 2*n ≤ k) : dist (Y n) (Y k) < ε/2 := by
        rw [Real.dist_eq]
        exact (((h n hn).1 k l).trans (sub_le_self _ (sq_nonneg _))).trans_lt (h n hn).2
      have a := b i hi (by unfold k; omega)
      have d := b j hj (by unfold k; omega)
      linarith [dist_triangle_right (Y i) (Y j) (Y k)]
    obtain ⟨d,t⟩ := cauchySeq_tendsto_of_complete cy
    refine ⟨d,C,t,hC,?_⟩
    filter_upwards [c] with i h
    apply le_of_tendsto ((tendsto_const_nhds (x := Y i)).sub t).abs
    filter_upwards [eventually_ge_atTop (2*i)] with j hj
    exact (h j hj).trans (sub_le_self _ (sq_nonneg _))
  · rintro ⟨d,C,_,hC,c⟩
    obtain ⟨N,h⟩ := eventually_atTop.mp c
    refine ⟨2*C,by positivity,?_⟩
    filter_upwards [eventually_ge_atTop N,rate_contract,twice_top.eventually decreasing] with i hi b m
    intro j hj
    have z : 4*windowRate j ≤ 3*windowRate i := by linarith [m j hj]
    have p := pow_le_pow_left₀ (by unfold windowRate; positivity)
      (mul_le_mul_of_nonneg_left z hC) 2
    rw [abs_le]
    obtain ⟨a,e⟩ := abs_le.mp (h i hi)
    obtain ⟨f,g⟩ := abs_le.mp (h j (by omega))
    constructor <;> linarith [sq_nonneg (C*windowRate i)]

theorem squareRH : check (fun i => squareError i^2) ↔ RiemannHypothesis := by
  rw [exactRate]
  have t : Tendsto (fun i => squareError i^2) atTop (𝓝 0) := by
    simpa using NativeGainRH.vanishes.pow 2
  constructor
  · rintro ⟨d,C,h,hC,c⟩
    have z := tendsto_nhds_unique h t
    subst d
    apply (readout_iff_rh ∅ (fun _ => 0)).mp
    apply (dyadic_criterion _ _).mpr
    apply window_rate_of_square
    refine ⟨C,hC,?_⟩
    filter_upwards [c] with i e
    apply le_of_sq_le_sq _ (by unfold windowRate; positivity)
    rw [sq_abs]
    simpa only [sub_zero,abs_of_nonneg (sq_nonneg (squareError i))] using e
  · intro rh
    obtain ⟨C,hC,c⟩ := square_rate rh
    refine ⟨0,C,t,hC,?_⟩
    filter_upwards [c] with i e
    have w := pow_le_pow_left₀ (abs_nonneg _) e 2
    rw [sq_abs] at w
    simpa only [sub_zero,abs_of_nonneg (sq_nonneg (squareError i))] using w

#print axioms squareRH
#print axioms exactRate
end
end NativeTailRate
