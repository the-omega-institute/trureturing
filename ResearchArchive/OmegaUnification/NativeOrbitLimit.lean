import NativeMeeting
namespace NativeOrbitLimit
open NativeWords NativeMeeting NativeCalibrationLimit NativeExpandingRH Filter Real
open scoped Topology
noncomputable section

def limitAt (F : ℕ → ℕ) (Y : ℕ → ℝ) (i : ℕ) (d : ℝ) :=
  Tendsto (fun k : ℕ => Y (F^[k] i)) atTop (𝓝 d)

theorem recover (F : ℕ → ℕ) (Y : ℕ → ℝ) (g : ∀ᶠ i in atTop, 2*i ≤ F i)
    (s : single F Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      ∃! d : ℝ, limitAt F Y i d ∧ |Y i-d| ≤ (C*windowRate i)^2 := by
  obtain ⟨C,hC,c⟩ := s
  obtain ⟨N,h⟩ := eventually_atTop.mp (g.and c)
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (N+1)] with i hi
  have grow (k : ℕ) : i+k ≤ F^[k] i := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      have := (h (F^[k] i) (by omega)).1
      omega
  have u : Tendsto (fun n => (C*windowRate n)^2) atTop (𝓝 0) := by
    simpa using (decay.const_mul C).pow 2
  have cy : CauchySeq (fun k : ℕ => Y (F^[k] i)) := by
    rw [Metric.cauchySeq_iff]
    intro ε he
    obtain ⟨K,w⟩ := eventually_atTop.mp (u.eventually (gt_mem_nhds (half_pos he)))
    have b (k l : ℕ) (hk : K ≤ k) : dist (Y (F^[k] i)) (Y (F^[l+k] i)) < ε/2 := by
      have z := grow k
      rw [Real.dist_eq,Function.iterate_add_apply]
      exact ((along F Y C N h _ l (by omega : N ≤ F^[k] i)).trans
        (sub_le_self _ (sq_nonneg _))).trans_lt (w _ (by omega))
    refine ⟨K,fun m hm n hn => ?_⟩
    have a := b m n hm
    have d := b n m hn
    rw [Nat.add_comm n m] at a
    exact (dist_triangle_right _ _ (Y (F^[m+n] i))).trans_lt (by linarith)
  obtain ⟨d,t⟩ := cauchySeq_tendsto_of_complete cy
  refine ⟨d,⟨t,?_⟩,fun z e => tendsto_nhds_unique e.1 t⟩
  apply le_of_tendsto ((tendsto_const_nhds (x := Y i)).sub t).abs
  exact Eventually.of_forall fun k =>
    (along F Y C N h i k (by omega)).trans (sub_le_self _ (sq_nonneg _))

theorem equivalence (F : ℕ → ℕ) (Y : ℕ → ℝ) (g : ∀ᶠ i in atTop, 2*i ≤ F i) :
    single F Y ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      ∃! d : ℝ, limitAt F Y i d ∧ |Y i-d| ≤ (C*windowRate i)^2 := by
  refine ⟨recover F Y g,?_⟩
  rintro ⟨C,hC,c⟩
  obtain ⟨N,h⟩ := eventually_atTop.mp c
  refine ⟨2*C,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop N,g,rate_contract,twice_top.eventually decreasing]
    with i hi gi b m
  obtain ⟨d,⟨t,x⟩,_⟩ := h i hi
  obtain ⟨e,⟨u,y⟩,_⟩ := h (F i) (by omega)
  have v : limitAt F Y (F i) d := by
    unfold limitAt at *
    simpa only [Function.comp_def,Function.iterate_succ_apply] using
      t.comp (tendsto_add_atTop_nat 1)
  have de := tendsto_nhds_unique u v
  subst e
  have z : 4*windowRate (F i) ≤ 3*windowRate i := by linarith [m _ gi]
  have p := pow_le_pow_left₀ (by unfold windowRate; positivity)
    (mul_le_mul_of_nonneg_left z hC) 2
  rw [abs_le] at x y ⊢
  constructor <;> linarith [sq_nonneg (C*windowRate i)]

#print axioms equivalence
#print axioms recover
end
end NativeOrbitLimit
