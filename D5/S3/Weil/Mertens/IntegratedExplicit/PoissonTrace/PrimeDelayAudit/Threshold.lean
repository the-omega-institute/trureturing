/- GID: D5/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/Threshold
   generality: I
   mirror-B: D5/B/S3/Weil/Mertens/IntegratedExplicit/PoissonTrace/PrimeDelayAudit/Threshold
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A prime admits a uniform inverse bound for finite calibrated lag recovery exactly when it is at least eleven. -/

import D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.ProbabilityInstability
import D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit.Stability

namespace D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit

/-- A bound must hold for every positive horizon and every finite discrepancy. -/
def UniformInverseBound (p : ℕ) : Prop :=
  ∃ C : ℝ, ∀ n : ℕ, 0 < n → ∀ x : ℕ → ℝ, x 0 = 0 →
    (∀ i, n < i → x i = 0) → ∀ D : ℝ, 0 ≤ D →
    (∀ j, 0 < j → j ≤ n → |normalizedJump (1/Real.sqrt p) x j| ≤ D) →
    ∀ i, |x i| ≤ C*D

private theorem parameter_positive {p : ℕ} (hp : p.Prime) :
    0 ≤ 1/Real.sqrt p ∧ 1/Real.sqrt p < 1 := by
  have pR : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have hs : 1 < Real.sqrt (p:ℝ) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one pR
  exact ⟨by positivity, (div_lt_iff₀ (zero_lt_one.trans hs)).2 (by simpa using hs)⟩

private theorem low_prime_classification {p : ℕ} (hp : p.Prime) (h : p < 11) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  have b := hp.two_le
  interval_cases p <;> first | decide | norm_num at hp

/-- At each low register, every proposed inverse bound fails on genuine
positive-lag preparations with possibly different laws and a common horizon. -/
theorem small_prime_probability_instability {p : ℕ} (hp : p.Prime) (h : p < 11) (C : ℝ) :
    ∃ n : ℕ, 0 < n ∧ ∃ a b : ℕ → ℝ, LagLaw n a ∧ LagLaw n b ∧
      ∀ j, C * |normalizedJump (1/Real.sqrt p) (fun k => a k - b k) j| < |a 1-b 1| := by
  have low := low_prime_classification hp h
  obtain ⟨σ, σlow, _, zero⟩ := certified_character_root p low
  have valid : EndpointBracketValid p (exponentLower p) (exponentUpper p) :=
    of_decide_eq_true (endpoint_sign_certificates p low)
  have posRat : 0 < exponentLower p := valid.2.1.1
  have σpos : 0 < σ := (show (0:ℝ) < (exponentLower p:ℝ) by exact_mod_cast posRat).trans σlow
  obtain ⟨q0,q1⟩ := parameter_positive hp
  exact probability_instability q0 q1 σpos zero C

/-- Exactly the primes from eleven onward admit a dimension-independent
maximum-norm inverse error bound for the calibrated lag reconstruction. -/
theorem prime_uniform_stability_iff {p : ℕ} (hp : p.Prime) :
    UniformInverseBound p ↔ 11 ≤ p := by
  constructor
  · rintro ⟨C, uniform⟩
    by_contra! low
    obtain ⟨n,n0,a,b,ha,hb,adversary⟩ := small_prime_probability_instability hp low C
    let x := fun k => a k - b k
    let q := 1/Real.sqrt (p:ℝ)
    let readings := fun j => |normalizedJump q x j|
    let idx := Finset.range (n+1)
    have nonempty : idx.Nonempty := ⟨0,Finset.mem_range.mpr (Nat.succ_pos n)⟩
    let D := idx.sup' nonempty readings
    have D0 : 0 ≤ D :=
      (abs_nonneg (normalizedJump q x 0)).trans
        (Finset.le_sup' readings (Finset.mem_range.mpr (Nat.succ_pos n)))
    have x0 : x 0 = 0 := by simp [x,ha.1,hb.1]
    have supp (i : ℕ) (past : n < i) : x i = 0 := by
      simp [x,ha.2.1 i past,hb.2.1 i past]
    have bound := uniform n n0 x x0 supp D D0
      (fun j _ hj => Finset.le_sup' readings (Finset.mem_range.mpr (Nat.lt_succ_of_le hj))) 1
    obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' nonempty readings
    exact not_lt_of_ge bound (by simpa only [D, hj] using adversary j)
  · intro p_min
    refine ⟨9231/1000,fun n _ x origin support D D0 readings i => ?_⟩
    exact stable_from_eleven (by exact_mod_cast p_min) D0 n x origin support readings i

end D5.S3.Weil.Mertens.IntegratedExplicit.PoissonTrace.PrimeDelayAudit
