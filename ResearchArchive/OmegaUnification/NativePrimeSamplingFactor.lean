import NativePrimeFactor
import NativePrimeDistinct
namespace NativePrimeSamplingFactor
open NativePrimeFactor NativePrimeInvariant NativePrimeOrderNoise NativePrimeSigned
open NativePrimeSignedOrder NativeWords NativeGainRH Quaternion Filter Real Topology
local notation "Q" => Quaternion ℝ
noncomputable section

theorem nonzero : ∀ᶠ n in atTop, squareError n ≠ 0 := by
  by_cases h : ∃ i : ℕ, i ≠ 0 ∧ squareError i = 0
  · obtain ⟨i,hi,e⟩ := h
    filter_upwards [eventually_gt_atTop i] with n hn
    exact fun a => hn.ne (NativePrimeDistinct.injective i n hi (by omega) (e.trans a.symm))
  · filter_upwards [eventually_gt_atTop 0] with n hn
    exact fun a => h ⟨n,hn.ne',a⟩

theorem sample (a : ℕ → ℕ) (ha : Tendsto a atTop atTop) :
    Tendsto (fun n => signed (squareError (a n))) atTop (𝓝 0) ∧
    ∀ᶠ n in atTop, |squareError (a n)| ≤ 1/4 ∧ squareError (a n) ≠ 0 := by
  constructor
  · simpa [formula,Function.comp_def] using
      (Real.continuous_sin.tendsto _).comp ((vanishes.comp ha).const_mul 2)
  · refine ha.eventually (show ∀ᶠ i in atTop, |squareError i| ≤ 1/4 ∧ squareError i ≠ 0 from ?_)
    filter_upwards [nonzero,vanishes.abs.eventually (gt_mem_nhds
      (by norm_num : |(0:ℝ)| < 1/4))] with n hn e using ⟨le_of_lt e,hn⟩

def constantAt (F : (Fin 5 → ℝ) → ℝ) (i j : ℕ) :=
  ∃ k : ℝ, ∀ p : Q, fits (squareError i) (squareError j)
    |mid (squareError i) (squareError j)| p → F (obs p) = k

theorem sampled (F : (Fin 5 → ℝ) → ℝ) (hf : AnalyticOnNhd ℝ F Set.univ)
    (a b : ℕ → ℕ) (ha : Tendsto a atTop atTop) (hb : Tendsto b atTop atTop) :
    (∀ᶠ n in atTop, constantAt F (a n) (b n)) ↔
    (∀ p : Q, normSq p = 1 → F (obs p) = F (line (tag p))) := by
  obtain ⟨u,c⟩ := sample a ha
  obtain ⟨v,d⟩ := sample b hb
  apply factor F hf (fun n => squareError (a n)) (fun n => squareError (b n))
  · simpa only [mid,zero_mul,zero_div] using (u.mul v).div_const (2:ℝ)
  · filter_upwards [c,d] with n h k using ⟨h.1,k.1,h.2,k.2⟩

theorem sparse (F : (Fin 5 → ℝ) → ℝ) (hf : AnalyticOnNhd ℝ F Set.univ) :
    (∀ N : ℕ, ∃ i ≥ N, ∃ j ≥ N, constantAt F i j) ↔
    (∀ p : Q, normSq p = 1 → F (obs p) = F (line (tag p))) := by
  constructor
  · intro h
    choose a ha b hb c using h
    have ta : Tendsto a atTop atTop := tendsto_atTop_mono ha tendsto_id
    have tb : Tendsto b atTop atTop := tendsto_atTop_mono hb tendsto_id
    exact (sampled F hf a b ta tb).mp (Eventually.of_forall c)
  · intro h N
    refine ⟨N,le_rfl,N,le_rfl,F (line (mid (squareError N) (squareError N))),?_⟩
    intro p hp
    rw [h p hp.1,lock hp]

#print axioms sparse
#print axioms nonzero
#print axioms sample
#print axioms sampled
end
end NativePrimeSamplingFactor
