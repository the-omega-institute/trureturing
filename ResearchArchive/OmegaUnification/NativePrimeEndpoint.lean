import NativePrimeSlack
namespace NativePrimeEndpoint
open NativePrimeSlack NativeHopfOrderPeak NativePrimeMeshRH
open NativePrimeInvariant NativePrimeSigned NativePrimeSignedOrder NativePrimeOrderNoise
open NativePrimeFactor NativePrimeSamplingFactor NativePrimeObservableRH NativeWords NativeGainRH
open Quaternion Real Filter Topology
noncomputable section

theorem unitRotor (x y : ℝ) : normSq (rotor x y) = 1 := by
  rw [rotor,map_mul]
  simp [X,Y,normSq_def',← sq,Real.cos_sq_add_sin_sq]

theorem erased (x y ε : ℝ) (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2) :
    (∃ q, fits x y ε q ∧ tag q = 0) ↔ 2*|mid x y| ≤ ε := by
  constructor
  · rintro ⟨q,h,t⟩
    have a := stability h
    rw [t,zero_sub,abs_neg] at a
    linarith
  · intro h
    refine ⟨rotor x y,⟨unitRotor x y,?_⟩,NativePrimeSignedOrder.forward x y⟩
    have u := (midpoint x y |mid x y|).mp ((sharp x y _ hx hy).mpr (by
      rw [mid,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2)]
      linarith))
    intro i
    rw [sub_self,abs_zero,abs_sub_comm]
    exact ⟨le_trans (by positivity) h,(u i).trans h⟩

theorem threshold (x y c : ℝ) (hx : |x| ≤ 1/2) (hy : |y| ≤ 1/2)
    (h : mid x y ≠ 0) :
    (∃ q, fits x y (c*|mid x y|) q ∧ tag q = 0) ↔ 2 ≤ c := by
  rw [erased _ _ _ hx hy,mul_le_mul_iff_left₀ (abs_pos.mpr h)]

theorem blind :
    ∃ p : ℕ → Quaternion ℝ, (∀ᶠ n in atTop, closeFit 2 p n) ∧
      ∀ F : (Fin 5 → ℝ) → ℝ, AnalyticOnNhd ℝ F Set.univ →
      (∀ N : ℕ, ∃ i ≥ N, ∃ j ≥ N, constantAt F i j) →
      (∀ᶠ n in atTop, F (obs (p n)) = F (line 0)) ∧
      ∀ P d, sampledRate P (fun n => F (obs (p n))-F (line 0)) d := by
  have a (n : ℕ) : ∃ q, |squareError n| ≤ 1/2 →
      fits (squareError n) (squareError n) (2*|mid (squareError n) (squareError n)|) q ∧
      tag q = 0 := by
    by_cases h : |squareError n| ≤ 1/2
    · obtain ⟨q,v⟩ := (erased _ _ _ h h).mpr le_rfl
      exact ⟨q,fun _ => v⟩
    · exact ⟨1,fun e => (h e).elim⟩
  choose p b using a
  have u : ∀ᶠ n in atTop, closeFit 2 p n ∧ tag (p n) = 0 := by
    filter_upwards [vanishes.abs.eventually
      (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/2))] with n v
    exact b n (le_of_lt v)
  refine ⟨p,u.mono fun _ h => h.1,?_⟩
  intro F hf hs
  have v : ∀ᶠ n in atTop, F (obs (p n)) = F (line 0) := by
    filter_upwards [u] with n h
    rw [(sparse F hf).mp hs _ h.1.1,h.2]
  refine ⟨v,fun P d => ⟨0,le_rfl,?_⟩⟩
  filter_upwards [v] with n e
  intro _
  rw [e,sub_self,abs_zero]
  positivity

#print axioms threshold
#print axioms blind
end
end NativePrimeEndpoint
