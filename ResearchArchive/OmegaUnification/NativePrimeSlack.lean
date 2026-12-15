import NativePrimeMeshRH
namespace NativePrimeSlack
open NativePrimeMeshRH
open NativePrimeInvariant NativePrimeSigned NativePrimeSignedOrder NativePrimeOrderNoise
open NativePrimeFactor NativePrimeSamplingFactor NativePrimeObservableRH NativeWords NativeGainRH
open Quaternion Real Filter Topology
local notation "Q" => Quaternion ℝ
noncomputable section


def closeFit (c : ℝ) (p : ℕ → Q) (n : ℕ) :=
  fits (squareError n) (squareError n) (c * |mid (squareError n) (squareError n)|) (p n)

theorem compare (c : ℝ) (hc : c < 2) (p : ℕ → Q)
    (hp : ∀ᶠ n in atTop, closeFit c p n) (q : ℕ → Q) (hq : optimal q) :
    ∀ᶠ n in atTop, |tag (p n)| ≤ 2*|tag (q n)| ∧
      |tag (q n)| ≤ (1/(2-c))*|tag (p n)| := by
  filter_upwards [hp,hq] with n a b
  have h := stability a
  rw [← lock b] at h
  constructor
  · linarith [abs_sub_abs_le_abs_sub (tag (p n)) (tag (q n)),
      mul_le_mul_of_nonneg_right hc.le (abs_nonneg (tag (q n)))]
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by linarith : 0 < 2-c)]
    linarith [abs_sub_abs_le_abs_sub (tag (q n)) (tag (p n)),
      abs_sub_comm (tag (p n)) (tag (q n))]

theorem slackAxis (F : ℝ → ℝ) (hf : AnalyticAt ℝ F 0)
    (hn : ¬ ∀ᶠ z in 𝓝 (0:ℝ), F z = F 0) :
    ∃ d : ℕ, 0 < d ∧ ∀ (P : ℕ → Prop) (K : ℝ), 0 ≤ K → NativePrimeSparse.mesh P K → ∀ c : ℝ, c < 2 →
      ∀ p : ℕ → Q, (∀ᶠ n in atTop, closeFit c p n) →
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
  intro P K hk hm c hc p hp
  obtain ⟨q,hq⟩ := selection
  have cmp := compare c hc p hp q hq
  have a : Tendsto (fun n => signed (squareError n)) atTop (𝓝 0) := by
    simpa [formula,Function.comp_def] using
      (Real.continuous_sin.tendsto _).comp (vanishes.const_mul 2)
  have t : Tendsto (fun n => tag (p n)) atTop (𝓝 0) := by
    have m : Tendsto (fun n => mid (squareError n) (squareError n)) atTop (𝓝 0) := by
      simpa only [mid,zero_mul,zero_div] using (a.mul a).div_const (2:ℝ)
    have v : Tendsto (fun n => tag (q n)) atTop (𝓝 0) :=
      m.congr' (hq.mono fun _ h => (lock h).symm)
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    simp only [Real.norm_eq_abs]
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (cmp.mono fun _ h => h.1)
    simpa using v.abs.const_mul 2
  have u := hg.continuousAt.tendsto.comp t
  have pos := abs_pos.mpr ne
  have r : sampledRate P (fun n => tag (p n)^d) d ↔ RiemannHypothesis := by
    rw [← power P K hk hm q hq d hd]
    constructor
    · apply absorb P _ _ d hd ((1/(2-c))^d) (by exact pow_pos (one_div_pos.mpr (by linarith)) _)
      filter_upwards [cmp] with n h
      rw [abs_pow,abs_pow,← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h.2 _
    · apply absorb P _ _ d hd (2^d) (by positivity)
      filter_upwards [cmp] with n h
      rw [abs_pow,abs_pow,← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) h.1 _
  rw [← r]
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


theorem sampledSlack (F : (Fin 5 → ℝ) → ℝ) (hf : AnalyticOnNhd ℝ F Set.univ)
    (hs : ∀ N : ℕ, ∃ i ≥ N, ∃ j ≥ N, constantAt F i j)
    (hn : ∃ q : Q, normSq q = 1 ∧ F (obs q) ≠ F (line 0)) :
    ∃ d : ℕ, 0 < d ∧ ∀ (P : ℕ → Prop) (K : ℝ), 0 ≤ K → NativePrimeSparse.mesh P K → ∀ c : ℝ, 1 ≤ c → c < 2 →
      ∀ p : ℕ → Q, (∀ᶠ n in atTop, P n → closeFit c p n) →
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
  obtain ⟨d,hd,b⟩ := slackAxis _ (a 0 (Set.mem_univ _)) ne
  refine ⟨d,hd,?_⟩
  intro P K hk hm c lo hi p hp
  classical
  obtain ⟨q,hq⟩ := selection
  let z := fun n => if P n then p n else q n
  have hz : ∀ᶠ n in atTop, closeFit c z n := by
    filter_upwards [hp,hq] with n h v
    by_cases e : P n
    · simpa [closeFit,z,e] using h e
    simp only [closeFit,z,e]
    have l := le_mul_of_one_le_left (abs_nonneg (mid (squareError n) (squareError n))) lo
    exact ⟨v.1,fun i => ⟨(v.2 i).1.trans l,(v.2 i).2.trans l⟩⟩
  rw [← b P K hk hm c hi z hz]
  constructor <;> rintro ⟨C,hC,h⟩ <;> refine ⟨C,hC,?_⟩ <;>
    filter_upwards [hp,h] with n a u <;> intro e <;>
    simpa only [z,e,ite_true,f _ (a e).1] using u e

#print axioms sampledSlack
end
end NativePrimeSlack
