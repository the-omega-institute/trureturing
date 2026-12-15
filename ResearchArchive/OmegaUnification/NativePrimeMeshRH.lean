import NativePrimeObservableRH
import NativePrimeSparse
namespace NativePrimeMeshRH
open NativePrimeInvariant NativePrimeSigned NativePrimeSignedOrder NativePrimeOrderNoise
open NativePrimeFactor NativePrimeSamplingFactor NativePrimeObservableRH NativeWords NativeGainRH
open Quaternion Real Filter Topology
local notation "Q" => Quaternion ℝ
noncomputable section

def sampledRate (P : ℕ → Prop) (f : ℕ → ℝ) (d : ℕ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, P n → |f n| ≤ ((C*windowRate n)^2/2)^d

theorem power (P : ℕ → Prop) (K : ℝ) (hk : 0 ≤ K) (hm : NativePrimeSparse.mesh P K)
    (p : ℕ → Q) (hp : optimal p) (d : ℕ) (hd : 0 < d) :
    sampledRate P (fun n => tag (p n)^d) d ↔ RiemannHypothesis := by
  constructor
  · rintro ⟨C,hc,h⟩
    apply (NativePrimeSparse.sparse P K hk hm).mp
    refine ⟨2*C,by positivity,?_⟩
    filter_upwards [h,hp,vanishes.abs.eventually
      (gt_mem_nhds (by norm_num : |(0:ℝ)| < 1/2))] with n e a b
    intro hn
    have u := e hn
    rw [abs_pow] at u
    have q : |tag (p n)| ≤ (C*windowRate n)^2/2 := by
      by_contra! z
      exact (pow_lt_pow_left₀ z (by positivity) hd.ne').not_ge u
    rw [lock a,mid,← sq,abs_of_nonneg (by positivity)] at q
    have r : |signed (squareError n)| ≤ C*windowRate n := by
      apply le_of_sq_le_sq _ (by unfold windowRate; positivity)
      rw [sq_abs]
      linarith
    have v := (stable _ 0 (le_of_lt b) (by norm_num)).1
    rw [show signed 0 = 0 by simp [formula],sub_zero,sub_zero] at v
    linarith
  · intro rh
    obtain ⟨C,hc,h⟩ := (NativePrimePowerRate.power p hp d hd).mpr rh
    exact ⟨C,hc,h.mono fun _ a _ => a⟩

theorem absorb (P : ℕ → Prop) (f h : ℕ → ℝ) (d : ℕ) (hd : 0 < d) (K : ℝ) (hk : 0 < K)
    (e : ∀ᶠ n in atTop, |f n| ≤ K*|h n|) (r : sampledRate P h d) : sampledRate P f d := by
  obtain ⟨C,hc,b⟩ := r
  refine ⟨(K+1)*C,by positivity,?_⟩
  filter_upwards [e,b] with n a b'
  intro hn
  have u := b' hn
  rw [mul_assoc,mul_pow (K+1),mul_div_assoc,mul_pow]
  have p : 1 ≤ (K+1)^2 := by nlinarith
  have q : K ≤ ((K+1)^2)^d := by
    exact le_trans (by nlinarith : K ≤ (K+1)^2) (le_self_pow₀ p hd.ne')
  exact a.trans (mul_le_mul q u (abs_nonneg _) (by positivity))

theorem analyticRate (F : ℝ → ℝ) (hf : AnalyticAt ℝ F 0)
    (hn : ¬ ∀ᶠ z in 𝓝 (0:ℝ), F z = F 0) :
    ∃ d : ℕ, 0 < d ∧ ∀ (P : ℕ → Prop) (K : ℝ), 0 ≤ K → NativePrimeSparse.mesh P K → ∀ p : ℕ → Q, (∀ᶠ n in atTop, fits (squareError n) (squareError n)
      |mid (squareError n) (squareError n)| (p n)) →
      (sampledRate P (fun n => F (tag (p n))-F 0) d ↔ RiemannHypothesis) := by
  have f : AnalyticAt ℝ (fun z => F z - F 0) 0 := hf.sub analyticAt_const
  obtain ⟨d,g,hg,ne,e⟩ := f.exists_eventuallyEq_pow_smul_nonzero_iff.mpr
    (by simpa only [sub_eq_zero] using hn)
  simp only [sub_zero,smul_eq_mul] at e
  have hd : 0 < d := by
    have a := e.self_of_nhds
    by_contra! l
    simp [Nat.eq_zero_of_le_zero l] at a
    exact ne a.symm
  refine ⟨d,hd,?_⟩
  intro P K hk hm p hp
  have a : Tendsto (fun n => signed (squareError n)) atTop (𝓝 0) := by
    simpa [formula,Function.comp_def] using
      (Real.continuous_sin.tendsto _).comp (vanishes.const_mul 2)
  have t : Tendsto (fun n => tag (p n)) atTop (𝓝 0) := by
    have m : Tendsto (fun n => mid (squareError n) (squareError n)) atTop (𝓝 0) := by
      simpa only [mid,zero_mul,zero_div] using (a.mul a).div_const (2:ℝ)
    exact m.congr' (hp.mono fun _ h => (lock h).symm)
  have u := hg.continuousAt.tendsto.comp t
  have pos := abs_pos.mpr ne
  rw [← power P K hk hm p hp d hd]
  constructor
  · apply absorb P _ _ d hd (2/|g 0|) (by positivity)
    filter_upwards [t.eventually e,u.abs.eventually
      (lt_mem_nhds (by linarith : |g 0|/2 < |g 0|))] with n b c
    change |g 0|/2 < |g (tag (p n))| at c
    rw [b,abs_mul,div_mul_eq_mul_div,le_div_iff₀ pos]
    linarith [mul_le_mul_of_nonneg_left c.le (abs_nonneg (tag (p n)^d))]
  · apply absorb P _ _ d hd (|g 0|+1) (by positivity)
    filter_upwards [t.eventually e,u.abs.eventually
      (gt_mem_nhds (by linarith : |g 0| < |g 0|+1))] with n b c
    rw [b,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (le_of_lt c) (abs_nonneg _)

theorem observableRH (F : (Fin 5 → ℝ) → ℝ) (hf : AnalyticOnNhd ℝ F Set.univ)
    (hs : ∀ N : ℕ, ∃ i ≥ N, ∃ j ≥ N, constantAt F i j)
    (hn : ∃ q : Q, normSq q = 1 ∧ F (obs q) ≠ F (line 0)) :
    ∃ d : ℕ, 0 < d ∧ ∀ (P : ℕ → Prop) (K : ℝ), 0 ≤ K → NativePrimeSparse.mesh P K → ∀ p : ℕ → Q, optimal p →
      (sampledRate P (fun n => F (obs (p n))-F (line 0)) d ↔ RiemannHypothesis) := by
  have f := (sparse F hf).mp hs
  have a := axisAnalytic F hf
  have ne : ¬ ∀ᶠ t in 𝓝 (0:ℝ), F (line t) = F (line 0) := by
    intro h
    obtain ⟨q,u,v⟩ := hn
    apply v
    rw [f q u]
    have e : (fun t => F (line t)) =ᶠ[𝓝 (0:ℝ)] (fun _ => F (line 0)) := h
    exact congrFun (a.eq_of_eventuallyEq analyticOnNhd_const e) (tag q)
  obtain ⟨d,hd,b⟩ := analyticRate _ (a 0 (Set.mem_univ _)) ne
  refine ⟨d,hd,fun P K hk hm p hp => ?_⟩
  rw [← b P K hk hm p hp]
  constructor <;> rintro ⟨C,hC,h⟩ <;> refine ⟨C,hC,?_⟩ <;>
    filter_upwards [hp,h] with n a u
  · rwa [f _ a.1] at u
  · rwa [f _ a.1]

#print axioms observableRH
#print axioms power
end
end NativePrimeMeshRH
