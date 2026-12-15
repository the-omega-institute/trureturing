import NativeCalibrationLimit
namespace NativeOscillation
open NativeWords NativeGainRH NativeCalibrationLimit Real Filter
open scoped Topology
noncomputable section

def upperEdge (Y : ℕ → ℝ) (d : ℝ) :=
  (∀ b > d, ∀ᶠ i in atTop, Y i < b) ∧
  (∀ a < d, ∀ N : ℕ, ∃ i ≥ N, a < Y i)

theorem oneSide (Y : ℕ → ℝ) (d : ℝ) (t : upperEdge Y d) :
    test Y ↔ ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, Y i-d ≤ (C*windowRate i)^2 := by
  constructor
  · rintro ⟨C,hC,c⟩
    obtain ⟨N,v⟩ := eventually_atTop.mp c
    refine ⟨C,hC,?_⟩
    filter_upwards [eventually_ge_atTop N] with i hi
    by_contra! e
    let f (j : ℕ) := Y j - (C*windowRate j)^2
    have reach (k : ℕ) : ∃ j ≥ i+k, f i ≤ f j := by
      induction k with
      | zero => exact ⟨i,le_rfl,le_rfl⟩
      | succ k ih =>
        obtain ⟨j,hj,a⟩ := ih
        obtain ⟨m,hm,u⟩ := v j (by omega)
        exact ⟨m,by omega,a.trans (by unfold f; linarith)⟩
    have z : d < f i := by unfold f; linarith
    obtain ⟨K,w⟩ := eventually_atTop.mp (t.1 _ z)
    obtain ⟨j,hj,a⟩ := reach K
    exact (w j (by omega)).not_ge (a.trans (sub_le_self _ (sq_nonneg _)))
  · rintro ⟨C,hC,c⟩
    refine ⟨C+1,by positivity,?_⟩
    have u : Tendsto (fun j => ((C+1)*windowRate j)^2) atTop (𝓝 0) := by
      simpa using (decay.const_mul (C+1)).pow 2
    filter_upwards [c,eventually_ge_atTop 2] with i e hi
    have p : 0 < windowRate i := by
      have z : (1:ℝ) < i := by exact_mod_cast (show 1 < i by omega)
      have := Real.log_pos z
      unfold windowRate
      positivity
    have a : (C*windowRate i)^2 < ((C+1)*windowRate i)^2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    have b : Y i-((C+1)*windowRate i)^2 < d := by linarith
    obtain ⟨m,hm,hmd⟩ := exists_between b
    obtain ⟨K,w⟩ := eventually_atTop.mp (u.eventually (gt_mem_nhds (sub_pos.mpr hm)))
    obtain ⟨j,hj,v⟩ := t.2 m hmd (K+i+1)
    have q : ((C+1)*windowRate j)^2 < m-(Y i-((C+1)*windowRate i)^2) := w j (by omega)
    refine ⟨j,by omega,?_⟩
    linarith

def alt (n : ℕ) : ℝ := if n % 2 = 0 then 0 else 1

theorem periodicTest (Y : ℕ → ℝ) (h : ∀ i, Y (i+2) = Y i) : test Y := by
  refine ⟨0,le_rfl,?_⟩
  filter_upwards with i
  exact ⟨i+2,by omega,by simp [h]⟩

theorem alternating : test alt ∧ test (fun i => -alt i) ∧
    ¬ ∃ d : ℝ, Tendsto alt atTop (𝓝 d) := by
  have e (i : ℕ) : alt (i+2) = alt i := by unfold alt; rw [Nat.add_mod_right]
  refine ⟨periodicTest alt e,periodicTest _ (fun i => congrArg Neg.neg (e i)),?_⟩
  rintro ⟨d,t⟩
  obtain ⟨N,h⟩ := eventually_atTop.mp ((Metric.tendsto_nhds.mp t) (1/3) (by norm_num))
  have a := h (2*N) (by omega)
  have b := h (2*N+1) (by omega)
  rw [Real.dist_eq,alt,ite_eq_left (by omega),abs_lt] at a
  rw [Real.dist_eq,alt,ite_eq_right (by omega),abs_lt] at b
  linarith

#print axioms alternating
#print axioms oneSide
end
end NativeOscillation
