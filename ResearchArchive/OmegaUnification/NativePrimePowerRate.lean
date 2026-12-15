import NativePrimeInvariant
import Mathlib.Analysis.Analytic.IsolatedZeros
namespace NativePrimePowerRate
open NativePrimeInvariant NativePrimeSigned NativePrimeSignedOrder NativeWords NativeGainRH
open Quaternion Real Filter Topology
local notation "Q" => Quaternion ℝ
noncomputable section

def rate (f : ℕ → ℝ) (d : ℕ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, |f n| ≤ ((C*windowRate n)^2/2)^d

theorem absorb (f h : ℕ → ℝ) (d : ℕ) (hd : 0 < d) (K : ℝ) (hk : 0 < K)
    (e : ∀ᶠ n in atTop, |f n| ≤ K*|h n|) (r : rate h d) : rate f d := by
  obtain ⟨C,hc,b⟩ := r
  refine ⟨(K+1)*C,by positivity,?_⟩
  filter_upwards [e,b] with n a u
  rw [mul_assoc,mul_pow (K+1),mul_div_assoc,mul_pow]
  have p : 1 ≤ (K+1)^2 := by nlinarith
  have q : K ≤ ((K+1)^2)^d := by
    exact le_trans (by nlinarith : K ≤ (K+1)^2) (le_self_pow₀ p hd.ne')
  exact a.trans (mul_le_mul q u (abs_nonneg _) (by positivity))

theorem power (p : ℕ → Q) (hp : ∀ᶠ n in atTop, fits (squareError n) (squareError n)
    |mid (squareError n) (squareError n)| (p n)) (d : ℕ) (hd : 0 < d) :
    rate (fun n => tag (p n)^d) d ↔ RiemannHypothesis := by
  rw [← invariantRH p hp]
  constructor
  · rintro ⟨C,hc,h⟩
    refine ⟨C,hc,?_⟩
    filter_upwards [h] with n b
    rw [abs_pow] at b
    by_contra! e
    exact (pow_lt_pow_left₀ e (by positivity) hd.ne').not_ge b
  · rintro ⟨C,hc,h⟩
    refine ⟨C,hc,?_⟩
    filter_upwards [h] with n b
    rw [abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) b d

theorem analyticRate (F : ℝ → ℝ) (hf : AnalyticAt ℝ F 0)
    (hn : ¬ ∀ᶠ z in 𝓝 (0:ℝ), F z = F 0) :
    ∃ d : ℕ, 0 < d ∧ ∀ p : ℕ → Q, (∀ᶠ n in atTop, fits (squareError n) (squareError n)
      |mid (squareError n) (squareError n)| (p n)) →
      (rate (fun n => F (tag (p n))-F 0) d ↔ RiemannHypothesis) := by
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
  intro p hp
  have a : Tendsto (fun n => signed (squareError n)) atTop (𝓝 0) := by
    simpa [formula,Function.comp_def] using
      (Real.continuous_sin.tendsto _).comp (vanishes.const_mul 2)
  have t : Tendsto (fun n => tag (p n)) atTop (𝓝 0) := by
    have m : Tendsto (fun n => mid (squareError n) (squareError n)) atTop (𝓝 0) := by
      simpa only [mid,zero_mul,zero_div] using (a.mul a).div_const (2:ℝ)
    exact m.congr' (hp.mono fun _ h => (lock h).symm)
  have u := hg.continuousAt.tendsto.comp t
  have pos := abs_pos.mpr ne
  rw [← power p hp d hd]
  constructor
  · apply absorb _ _ d hd (2/|g 0|) (by positivity)
    filter_upwards [t.eventually e,u.abs.eventually
      (lt_mem_nhds (by linarith : |g 0|/2 < |g 0|))] with n b c
    change |g 0|/2 < |g (tag (p n))| at c
    rw [b,abs_mul,div_mul_eq_mul_div,le_div_iff₀ pos]
    linarith [mul_le_mul_of_nonneg_left c.le (abs_nonneg (tag (p n)^d))]
  · apply absorb _ _ d hd (|g 0|+1) (by positivity)
    filter_upwards [t.eventually e,u.abs.eventually
      (gt_mem_nhds (by linarith : |g 0| < |g 0|+1))] with n b c
    rw [b,abs_mul,mul_comm]
    exact mul_le_mul_of_nonneg_right (le_of_lt c) (abs_nonneg _)

#print axioms analyticRate
#print axioms absorb
#print axioms power
end
end NativePrimePowerRate
