/- GID: D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticBalancedWitnesses
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/Orthostochastic/OrthostochasticBalancedWitnesses
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Two distinct normalized positive four-term balance witnesses force an exact paired magnitude profile. -/
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

set_option autoImplicit false
open scoped BigOperators
namespace D5.S3.Quantum.Matrix.Orthostochastic.OrthostochasticBalancedWitnesses

/-- Distinct normalized sign choices for a positive four-term zero sum force
one of the three exact equal-pair magnitude profiles. -/
theorem two_distinct_normalized_balances_pair
    (p s t : Fin 4 → ℝ)
    (hp : ∀ i, 0 < p i)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (ht : ∀ i, t i = 1 ∨ t i = -1)
    (hs0 : s 0 = 1) (ht0 : t 0 = 1)
    (hzs : ∑ i, s i * p i = 0)
    (hzt : ∑ i, t i * p i = 0)
    (hne : s ≠ t) :
    (p 0 = p 1 ∧ p 2 = p 3) ∨
      (p 0 = p 2 ∧ p 1 = p 3) ∨
      (p 0 = p 3 ∧ p 1 = p 2) := by
  have hn : ¬ (s 1 = t 1 ∧ s 2 = t 2 ∧ s 3 = t 3) := by
    intro h
    apply hne
    funext i
    fin_cases i
    · exact hs0.trans ht0.symm
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have H0 := hp 0
  have H1 := hp 1
  have H2 := hp 2
  have H3 := hp 3
  have zs : p 0 + s 1 * p 1 + s 2 * p 2 + s 3 * p 3 = 0 := by
    simpa [Fin.sum_univ_succ, hs0, add_assoc] using hzs
  have zt : p 0 + t 1 * p 1 + t 2 * p 2 + t 3 * p 3 = 0 := by
    simpa [Fin.sum_univ_succ, ht0, add_assoc] using hzt
  rcases hs 1 with a|a <;> rcases hs 2 with b|b <;> rcases hs 3 with c|c <;>
    rcases ht 1 with d|d <;> rcases ht 2 with e|e <;> rcases ht 3 with f|f <;>
    rw [a,b,c] at zs <;> rw [d,e,f] at zt <;>
    rw [a,b,c,d,e,f] at hn <;>
    norm_num at zs zt hn
  all_goals first
  | exfalso; linarith only [zs,zt,H0,H1,H2,H3]
  | exact Or.inl ⟨by linarith only [zs,zt], by linarith only [zs,zt]⟩
  | exact Or.inr (Or.inl ⟨by linarith only [zs,zt], by linarith only [zs,zt]⟩)
  | exact Or.inr (Or.inr ⟨by linarith only [zs,zt], by linarith only [zs,zt]⟩)

/-- For the paired profile (0,1),(2,3), all normalized real sign witnesses
are precisely the two opposite signs within the two pairs, together with
the remaining balanced cut exactly if all magnitudes are equal. -/
theorem normalized_balances_paired01_iff
    (p s : Fin 4 → ℝ)
    (hp : ∀ i, 0 < p i)
    (h01 : p 0 = p 1) (h23 : p 2 = p 3)
    (hs : ∀ i, s i = 1 ∨ s i = -1)
    (hs0 : s 0 = 1) :
    (∑ i, s i * p i = 0) ↔
      (s 1 = -1 ∧ s 2 = 1 ∧ s 3 = -1) ∨
      (s 1 = -1 ∧ s 2 = -1 ∧ s 3 = 1) ∨
      (p 0 = p 2 ∧ s 1 = 1 ∧ s 2 = -1 ∧ s 3 = -1) := by
  have H0 := hp 0
  have H2 := hp 2
  have hz : (∑ i, s i * p i) = p 0 + s 1 * p 1 + s 2 * p 2 + s 3 * p 3 := by
    simp [Fin.sum_univ_succ, hs0, add_assoc]
  rw [hz]
  rcases hs 1 with a|a <;> rcases hs 2 with b|b <;> rcases hs 3 with c|c <;>
    rw [a,b,c] <;> norm_num
  all_goals first
  | (intro h; linarith only [h,h01,h23,H0,H2])
  | linarith only [h01,h23,H0,H2]
  | (constructor <;> intro h <;> linarith only [h,h01,h23,H0,H2])

/-- An arbitrary genuine signed zero sum can be normalized at coordinate zero
by global sign reversal, without changing any input magnitude. -/
theorem normalize_signed_balance
    (p e : Fin 4 → ℝ)
    (he : ∀ i, e i = 1 ∨ e i = -1)
    (hz : ∑ i, e i * p i = 0) :
    ∃ s : Fin 4 → ℝ, s 0 = 1 ∧
      (∀ i, s i = 1 ∨ s i = -1) ∧ ∑ i, s i * p i = 0 := by
  rcases he 0 with h|h
  · exact ⟨e,h,he,hz⟩
  · refine ⟨fun i => -e i, ?_, ?_, ?_⟩
    · change -e 0 = 1
      rw [h]
      norm_num
    · intro i
      rcases he i with h'|h' <;> simp [h']
    · simp only [neg_mul, Finset.sum_neg_distrib, hz, neg_zero]

/-- Each of the three equal-pair profiles provides two literal distinct
normalized zero-sum sign vectors. No positivity premise is needed in this
direction. -/
theorem paired_profile_two_normalized_balances
    (p : Fin 4 → ℝ)
    (hpair : (p 0 = p 1 ∧ p 2 = p 3) ∨
      (p 0 = p 2 ∧ p 1 = p 3) ∨
      (p 0 = p 3 ∧ p 1 = p 2)) :
    ∃ s t : Fin 4 → ℝ, s ≠ t ∧
      s 0 = 1 ∧ t 0 = 1 ∧
      (∀ i, s i = 1 ∨ s i = -1) ∧
      (∀ i, t i = 1 ∨ t i = -1) ∧
      (∑ i, s i * p i = 0) ∧ ∑ i, t i * p i = 0 := by
  rcases hpair with ⟨h01,h23⟩ | ⟨h02,h13⟩ | ⟨h03,h12⟩
  · refine ⟨![1,-1,1,-1], ![1,-1,-1,1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have h' := congrFun h 2
      norm_num at h'
    · norm_num
    · norm_num
    · intro i
      fin_cases i <;> norm_num
    · intro i
      fin_cases i <;> norm_num
    · simp [Fin.sum_univ_succ, h01, h23]
    · simp [Fin.sum_univ_succ, h01, h23]
  · refine ⟨![1,1,-1,-1], ![1,-1,-1,1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have h' := congrFun h 1
      norm_num at h'
    · norm_num
    · norm_num
    · intro i
      fin_cases i <;> norm_num
    · intro i
      fin_cases i <;> norm_num
    · simp [Fin.sum_univ_succ, h02, h13]
    · simp [Fin.sum_univ_succ, h02, h13]
  · refine ⟨![1,1,-1,-1], ![1,-1,1,-1], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro h
      have h' := congrFun h 1
      norm_num at h'
    · norm_num
    · norm_num
    · intro i
      fin_cases i <;> norm_num
    · intro i
      fin_cases i <;> norm_num
    · simp [Fin.sum_univ_succ, h03, h12]
    · simp [Fin.sum_univ_succ, h03, h12]


#print axioms two_distinct_normalized_balances_pair
#print axioms normalized_balances_paired01_iff
#print axioms normalize_signed_balance
#print axioms paired_profile_two_normalized_balances

end D5.S3.Quantum.Matrix.Orthostochastic.OrthostochasticBalancedWitnesses
