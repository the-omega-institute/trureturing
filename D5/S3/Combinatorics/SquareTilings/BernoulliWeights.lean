/- GID: D5/S3/Combinatorics/SquareTilings/BernoulliWeights
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:symbolic-square-tiling-proof)
   anchors: []
   utility: none
   digest: Develop bernoulli weights for the enumeration of square tilings of the binary cube. -/

import D5.S3.Combinatorics.SquareTilings.BernoulliDifferences

/-! Develop bernoulli weights for the enumeration of square tilings of the binary cube. -/

namespace GKW

open scoped BigOperators

def gkwBernoulliWeight (p : ℝ) {n : ℕ} (marks : Fin n → Bool) : ℝ :=
  ∏ i, if marks i then p else 1 - p

theorem gkwBernoulliMean_eq_sum (p : ℝ) {n : ℕ} (f : (Fin n → Bool) → ℝ) :
    gkwBernoulliMean p f = ∑ marks, gkwBernoulliWeight p marks * f marks := by
  induction n with
  | zero =>
    simp [gkwBernoulliMean, gkwBernoulliWeight]
    exact congrArg f (Subsingleton.elim _ _)
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n + 1) => Bool)).sum_comp]
    rw [Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, gkwBernoulliWeight, Fin.prod_univ_succ,
      Fin.cons_zero, Fin.cons_succ, mul_assoc, ← Finset.mul_sum]
    rw [Fintype.sum_bool]
    simp only [Bool.false_eq_true, ite_false, ite_true]
    simp only [gkwBernoulliMean, ih, gkwBernoulliWeight, Fin.consEquiv, Equiv.coe_fn_mk]
    ring

theorem gkwBernoulliProb_eq_sum (p : ℝ) {n : ℕ} (event : (Fin n → Bool) → Prop)
    [DecidablePred event] :
    gkwBernoulliProb p event = ∑ marks ∈ Finset.univ.filter event, gkwBernoulliWeight p marks := by
  unfold gkwBernoulliProb
  rw [gkwBernoulliMean_eq_sum, Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro marks _
  by_cases h : event marks <;> simp [h]

theorem gkwBernoulliWeight_eq_powers (p : ℝ) {n : ℕ} (marks : Fin n → Bool) :
    let k := (Finset.univ.filter fun i => marks i = true).card
    gkwBernoulliWeight p marks = p^k * (1 - p)^(n-k) := by
  dsimp
  rw [gkwBernoulliWeight, Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  congr 2
  have h := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin n))) (fun i => marks i = true)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  omega



theorem gkwBernoulliWeight_negLog_lower {p : ℝ} (hp : 0 < p) (hp₁ : p < 1)
    {n : ℕ} (marks : Fin n → Bool) :
    let k := (Finset.univ.filter fun i => marks i = true).card
    (k : ℝ) * Real.log p⁻¹ + (n - k : ℝ) * p ≤ -Real.log (gkwBernoulliWeight p marks) := by
  let k := (Finset.univ.filter fun i => marks i = true).card
  change (k : ℝ) * Real.log p⁻¹ + (n - k : ℝ) * p ≤ -Real.log (gkwBernoulliWeight p marks)
  have hk : k ≤ n := by
    simpa [k] using Finset.card_filter_le (Finset.univ : Finset (Fin n))
      (fun i => marks i = true)
  have hp' : 0 < 1 - p := sub_pos.mpr hp₁
  have hlog : Real.log (1 - p) ≤ -p := by
    linarith only [Real.log_le_sub_one_of_pos hp']
  have hcast : ((n - k : ℕ) : ℝ) = n - k := Nat.cast_sub hk
  rw [gkwBernoulliWeight_eq_powers, Real.log_mul (pow_ne_zero _ hp.ne') (pow_ne_zero _ hp'.ne'),
    Real.log_pow, Real.log_pow, Real.log_inv]
  change _ ≤ -((k : ℝ) * Real.log p + ((n - k : ℕ) : ℝ) * Real.log (1 - p))
  rw [hcast]
  have hNk : 0 ≤ (n - k : ℝ) := sub_nonneg.mpr (by exact_mod_cast hk)
  have h := mul_le_mul_of_nonneg_left hlog hNk
  linarith only [h]

theorem gkwBernoulliProb_le_card_mul {p cap : ℝ} {n : ℕ}
    (event : (Fin n → Bool) → Prop) [DecidablePred event]
    (hcap : ∀ marks, event marks → gkwBernoulliWeight p marks ≤ cap) :
    gkwBernoulliProb p event ≤ ((Finset.univ.filter event).card : ℝ) * cap := by
  rw [gkwBernoulliProb_eq_sum]
  calc
    _ ≤ ∑ _ ∈ Finset.univ.filter event, cap :=
      Finset.sum_le_sum fun marks hm => hcap marks (Finset.mem_filter.mp hm).2
    _ = _ := by simp

end GKW
