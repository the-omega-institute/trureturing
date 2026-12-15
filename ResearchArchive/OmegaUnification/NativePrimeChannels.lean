import NativePrimeEndpoint
namespace NativePrimeChannels
open NativePrimeSlack NativePrimeMeshRH
open NativePrimeInvariant NativePrimeSigned NativePrimeSignedOrder NativePrimeOrderNoise
open NativePrimeFactor NativePrimeSamplingFactor NativePrimeObservableRH NativeWords NativeGainRH
open Quaternion Real Filter Topology
noncomputable section

theorem coordinate (x ε : ℝ) (p : Quaternion ℝ) (h : fits x x ε p)
    (i : Fin 5) (hi : i ≠ 0) : |signed x - obs p i| ≤ ε := by
  have l : leftRead (rotor x x) = (signed x,signed x) := splitRead x x
  obtain ⟨a,b⟩ := h.2 i
  unfold obs at a b
  rw [l] at a
  rw [reverseRead] at b
  fin_cases i
  · exact (hi rfl).elim
  · exact a
  · exact a
  · exact b
  · exact b

theorem estimates (c : ℝ) :
    ∀ᶠ n in atTop, ∀ p : ℕ → Quaternion ℝ, closeFit c p n →
      ∀ i : Fin 5, i ≠ 0 →
      |squareError n| ≤ 4*|obs (p n) i| ∧ |obs (p n) i| ≤ 3*|squareError n| ∧
      |signed (squareError n)-obs (p n) i| ≤ |signed (squareError n)|/2 := by
  have t : Tendsto (fun n => signed (squareError n)) atTop (𝓝 0) := by
    simpa [formula,Function.comp_def] using
      (Real.continuous_sin.tendsto _).comp (vanishes.const_mul 2)
  filter_upwards [vanishes.abs.eventually (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/2)),
    (t.abs.const_mul c).eventually (gt_mem_nhds (by simp : c*|(0:ℝ)| < 1))] with n hn small
  intro p h i hi
  have b := stable _ 0 (le_of_lt hn) (by norm_num)
  rw [show signed 0 = 0 by simp [formula],sub_zero,sub_zero] at b
  have a := coordinate _ _ _ h i hi
  rw [mid,abs_div,abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at a
  change c*|signed (squareError n)| < 1 at small
  have u : |signed (squareError n)-obs (p n) i| ≤ |signed (squareError n)|/2 := by
    linarith [mul_le_mul_of_nonneg_right small.le (abs_nonneg (signed (squareError n)))]
  refine ⟨?_,?_,u⟩
  · linarith [abs_sub_abs_le_abs_sub (signed (squareError n)) (obs (p n) i)]
  · linarith [abs_sub_abs_le_abs_sub (obs (p n) i) (signed (squareError n)),
      abs_sub_comm (obs (p n) i) (signed (squareError n))]

theorem channelRH (P : ℕ → Prop) (K : ℝ) (hk : 0 ≤ K) (hm : NativePrimeSparse.mesh P K)
    (c : ℝ) (p : ℕ → Quaternion ℝ) (hp : ∀ᶠ n in atTop, P n → closeFit c p n)
    (i : ℕ → Fin 5) (hi : ∀ n, i n ≠ 0) :
    (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, P n → |obs (p n) (i n)| ≤ C*windowRate n) ↔
      RiemannHypothesis := by
  rw [← NativePrimeSparse.sparse P K hk hm]
  constructor <;> rintro ⟨C,hC,h⟩
  · refine ⟨4*C,by positivity,?_⟩
    filter_upwards [hp,h,estimates c] with n a b e
    intro u
    linarith [(e p (a u) _ (hi n)).1,b u]
  · refine ⟨3*C,by positivity,?_⟩
    filter_upwards [hp,h,estimates c] with n a b e
    intro u
    linarith [(e p (a u) _ (hi n)).2.1,b u]

theorem simultaneous :
    ∃ p : ℕ → Quaternion ℝ, (∀ᶠ n in atTop, closeFit 2 p n) ∧
      (∀ F : (Fin 5 → ℝ) → ℝ, AnalyticOnNhd ℝ F Set.univ →
        (∀ N : ℕ, ∃ i ≥ N, ∃ j ≥ N, constantAt F i j) →
        ∀ᶠ n in atTop, F (obs (p n)) = F (line 0)) ∧
      ∀ (P : ℕ → Prop) (K : ℝ), 0 ≤ K → NativePrimeSparse.mesh P K →
        ∀ i : ℕ → Fin 5, (∀ n, i n ≠ 0) →
        ((∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, P n → |obs (p n) (i n)| ≤ C*windowRate n) ↔
          RiemannHypothesis) := by
  obtain ⟨p,hp,b⟩ := NativePrimeEndpoint.blind
  exact ⟨p,hp,fun F hf hs => (b F hf hs).1,fun P K hk hm =>
    channelRH P K hk hm 2 p (hp.mono fun _ a _ => a)⟩

#print axioms simultaneous
#print axioms channelRH
end
end NativePrimeChannels
