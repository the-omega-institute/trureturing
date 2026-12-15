import NativeCalibrationLimit
namespace NativeBaseline
open NativeWords NativeGainRH NativeCalibrationLimit Real Filter
open scoped Topology
noncomputable section

theorem oneSide (Y : ℕ → ℝ) (d : ℝ) (t : Tendsto Y atTop (𝓝 d)) :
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
    obtain ⟨K,w⟩ := eventually_atTop.mp (t.eventually (gt_mem_nhds z))
    obtain ⟨j,hj,a⟩ := reach K
    exact (w j (by omega)).not_ge (a.trans (sub_le_self _ (sq_nonneg _)))
  · rintro ⟨C,hC,c⟩
    refine ⟨C+1,by positivity,?_⟩
    have u : Tendsto (fun j => Y j - ((C+1)*windowRate j)^2) atTop (𝓝 d) := by
      simpa using t.sub ((decay.const_mul (C+1)).pow 2)
    filter_upwards [c,eventually_ge_atTop 2] with i e hi
    have p : 0 < windowRate i := by
      have z : (1:ℝ) < i := by exact_mod_cast (show 1 < i by omega)
      have := Real.log_pos z
      unfold windowRate
      positivity
    have a : (C*windowRate i)^2 < ((C+1)*windowRate i)^2 :=
      pow_lt_pow_left₀ (by linarith) (by positivity) (by decide)
    have b : Y i-((C+1)*windowRate i)^2 < d := by linarith
    obtain ⟨j,hj,v⟩ := ((eventually_gt_atTop i).and (u.eventually (lt_mem_nhds b))).exists
    refine ⟨j,hj,?_⟩
    linarith

theorem both (Y : ℕ → ℝ) (d : ℝ) (t : Tendsto Y atTop (𝓝 d)) :
    (test Y ∧ test (fun i => -Y i)) ↔
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop, |Y i-d| ≤ (C*windowRate i)^2 := by
  rw [oneSide Y d t,oneSide _ (-d) t.neg]
  constructor
  · rintro ⟨⟨A,hA,a⟩,⟨B,hB,b⟩⟩
    refine ⟨A+B,by positivity,?_⟩
    filter_upwards [a,b] with i u v
    have p : 0 ≤ windowRate i := by unfold windowRate; positivity
    rw [abs_le]
    constructor
    · have z := pow_le_pow_left₀ (by positivity : 0 ≤ B*windowRate i)
        (mul_le_mul_of_nonneg_right (by linarith : B ≤ A+B) p) 2
      linarith
    · exact u.trans (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right (by linarith : A ≤ A+B) p) 2)
  · rintro ⟨C,hC,c⟩
    refine ⟨⟨C,hC,?_⟩,⟨C,hC,?_⟩⟩
    · exact c.mono fun i h => (abs_le.mp h).2
    · filter_upwards [c] with i h
      linarith [(abs_le.mp h).1]

theorem asymmetry : test (fun n => -windowRate n) ∧ ¬ test windowRate := by
  refine ⟨?_,fails⟩
  apply (oneSide _ 0 (by simpa using decay.neg)).mpr
  refine ⟨0,le_rfl,?_⟩
  filter_upwards with i
  have h : 0 ≤ windowRate i := by unfold windowRate; positivity
  simpa using h

#print axioms asymmetry
#print axioms oneSide
#print axioms both
end
end NativeBaseline
