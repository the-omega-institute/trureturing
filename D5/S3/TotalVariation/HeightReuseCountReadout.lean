/- GID: D5/S3/TotalVariation/HeightReuseCountReadout
   generality: G
   mirror-B: D5/B/S3/TotalVariation/HeightReuseCountReadout
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Agreement counts recover the number of reused gates with the full sharp total-variation gain. -/
import D5.S3.TotalVariation.HeightReuseInverseGain
import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Tactic

noncomputable section
open Finset Polynomial D5.S3.TotalVariation.Pinsker D5.S3.TotalVariation.HeightReuseInverseGain
namespace D5.S3.TotalVariation.HeightReuseCountReadout

/-- A word records the set of gates that report agreement, or the set of gates that reuse. -/
def countBits {d : ℕ} (word : Fin d → Bool) : Fin (d+1) :=
  ⟨(univ.filter (fun i => word i = true)).card, by
    have := card_filter_le (univ : Finset (Fin d)) (fun i => word i = true)
    simpa using Nat.lt_succ_of_le this⟩

/-- The probability of a labelled agreement bit, conditional on that gate's reuse bit. -/
def bitLaw (reuse agree : Bool) : ℝ :=
  if reuse then (if agree then 3/4 else 1/4) else 1/2

/-- Count histogram for any signed mask weights; a probability law gives actual frequencies. -/
def observedCounts {d : ℕ} (w : (Fin d → Bool) → ℝ) (k : Fin (d+1)) : ℝ :=
  ∑ r, w r * ∑ o : Fin d → Bool, if countBits o = k then ∏ i,bitLaw (r i) (o i) else 0

/-- Polynomial whose coefficient of degree m decodes the weight of m reused gates. -/
def countColumn (d k : ℕ) : ℝ[X] := (3-2*X)^(d-k) * (2*X-1)^k

private theorem prod_by_count {A : Type*} [CommMonoid A] {d : ℕ}
    (w : Fin d → Bool) (a b : A) :
    (∏ i, if w i = true then b else a) = a^(d-(countBits w).val) * b^(countBits w).val := by
  classical
  rw [Finset.prod_ite]
  simp only [prod_const]
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset (Fin d)))
    (p := fun i => w i = true)
  simp only [card_univ, Fintype.card_fin] at h
  simp only [countBits,Fin.val_mk]
  rw [mul_comm]
  congr 2
  omega

private theorem conditional_count {d : ℕ} (r : Fin d → Bool) :
    (∑ o : Fin d → Bool, C (∏ i, bitLaw (r i) (o i)) * countColumn d (countBits o)) =
      X^(countBits r).val := by
  classical
  let f (i : Fin d) (v : Bool) : ℝ[X] :=
    C (bitLaw (r i) v) * (if v = true then 2*X-1 else 3-2*X)
  have collapse (i : Fin d) : (∑ v, f i v) = if r i = true then X else 1 := by
    cases h : r i <;> apply Polynomial.funext <;> intro x <;> norm_num [f,h,bitLaw] <;> ring
  have word (o : Fin d → Bool) :
      C (∏ i, bitLaw (r i) (o i)) * countColumn d (countBits o) = ∏ i,f i (o i) := by
    rw [map_prod, countColumn, ←prod_by_count, ←prod_mul_distrib]
  simp_rw [word]
  rw [←Fintype.prod_sum]
  simp_rw [collapse]
  simpa using prod_by_count r (1 : ℝ[X]) X

/-- The observed count histogram recovers the generating polynomial for the reuse count for
arbitrary mask weights, including nonexchangeable priors. -/
theorem count_law_reconstruction {d : ℕ} (w : (Fin d → Bool) → ℝ) :
    (∑ k : Fin (d+1), C (observedCounts w k) * countColumn d k) =
       ∑ r : Fin d → Bool, C (w r) * X^(countBits r).val := by
  classical
  simp only [observedCounts,map_sum,map_mul,sum_mul,mul_assoc]
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  rw [←Finset.mul_sum, ←conditional_count r]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro o _
  simp [apply_ite,ite_mul]

private def positiveColumn (d k : ℕ) : ℕ[X] := (3+2*X)^(d-k)*(1+2*X)^k
private def magnitudes (d k : ℕ) : ℝ[X] := (positiveColumn d k).map (Nat.castRingHom ℝ)

private theorem signed_column (d k : ℕ) :
    countColumn d k = C ((-1:ℝ)^k) * (magnitudes d k).comp (C (-1)*X) := by
  simp [countColumn,magnitudes,positiveColumn, add_comp, mul_comp, pow_comp]
  rw [show (2*X-1 : ℝ[X]) = (-1)*(1+2*(-X)) by ring, mul_pow]
  ring

private theorem absolute_coefficient (d k m : ℕ) :
    |(countColumn d k).coeff m| = (magnitudes d k).coeff m := by
  rw [signed_column,coeff_C_mul,comp_C_mul_X_coeff]
  simp [abs_mul,abs_pow,magnitudes]

private theorem column_size {d : ℕ} (k : Fin (d+1)) :
    (∑ m : Fin (d+1), |(countColumn d k).coeff m|) = 5^(d-k.val)*3^k.val := by
  have h : (magnitudes d k).natDegree ≤ d := by
    simp [magnitudes,positiveColumn]
    compute_degree
    all_goals have := k.isLt; omega
  simp_rw [absolute_coefficient]
  rw [Fin.sum_univ_eq_sum_range]
  have he := eval_eq_sum_range' (Nat.lt_succ_of_le h) (1:ℝ)
  simp only [one_pow,mul_one] at he
  rw [←he]
  norm_num [magnitudes,positiveColumn]

/-- Decoding from the number k of agreements to the number m of reuses. -/
def countDecoder (d : ℕ) (m k : Fin (d+1)) : ℝ := (countColumn d k).coeff m

private theorem nonzero_size (n : ℕ) (k : Fin (n+2)) (hk : k.val ≠ 0) :
    (∑ m, |countDecoder (n+1) m k|) ≤ 3*5^n := by
  rw [show (∑ m, |countDecoder (n+1) m k|) = _ from column_size k]
  obtain ⟨t,ht⟩ := Nat.exists_eq_succ_of_ne_zero hk
  have ht' : t ≤ n := by have := k.isLt; omega
  rw [ht,Nat.succ_sub_succ_eq_sub,pow_succ]
  calc (5:ℝ)^(n-t)*(3^t*3) ≤ 5^(n-t)*(5^t*3) := by
         gcongr
         norm_num
       _ = 3*5^n := by rw [←mul_assoc,←pow_add,Nat.sub_add_cancel ht',mul_comm]

private theorem all_size (n : ℕ) (k : Fin (n+2)) :
    (∑ m, |countDecoder (n+1) m k|) ≤ 5^(n+1) := by
  by_cases h : k.val=0
  · simpa [countDecoder, column_size,h] using (column_size k).le
  · have hp : 0 ≤ (5:ℝ)^n := by positivity
    rw [pow_succ]
    linarith [nonzero_size n k h]

private theorem extremal_pair (n : ℕ) :
    totalVariation (fun m => countDecoder (n+1) m 0) (fun m => countDecoder (n+1) m 1) =
      4*5^n := by
  have addabs (m : Fin (n+2)) : |countDecoder (n+1) m 0-countDecoder (n+1) m 1| =
      |countDecoder (n+1) m 0| + |countDecoder (n+1) m 1| := by
    simp only [countDecoder,Fin.val_zero,Fin.val_one, signed_column,coeff_C_mul,comp_C_mul_X_coeff,
      pow_zero,one_mul,pow_one,neg_one_mul,sub_neg_eq_add,←add_mul,abs_mul,
      abs_pow,abs_neg,abs_one,one_pow,mul_one]
    simp [magnitudes,abs_of_nonneg]
    positivity
  unfold totalVariation
  simp_rw [addabs]
  rw [sum_add_distrib]
  change (1/2 : ℝ)*((∑ m : Fin (n+2), |(countColumn (n+1) (0 : Fin (n+2))).coeff m|)+
    (∑ m : Fin (n+2), |(countColumn (n+1) (1 : Fin (n+2))).coeff m|)) = _
  rw [column_size, column_size]
  simp [pow_succ]
  ring

private theorem gain_if_nonnegative (n : ℕ) (B : ℝ) (hB : 0≤B) :
    (∀ e : Fin (n+2) → ℝ, (∑ k,e k)=0 →
      totalVariation (decode (countDecoder (n+1)) e) 0 ≤ B*errorSize e) ↔ 4*5^n ≤ B := by
  rw [signed_gain_iff_columns _ hB]
  constructor
  · intro cols
    exact (extremal_pair n).symm.trans_le (cols 0 1)
  · intro bound a b
    by_cases h : a=b
    · subst b; simpa [totalVariation] using hB
    have one : a.val ≠ 0 ∨ b.val ≠ 0 := by
      by_contra! hh
      exact h (Fin.ext (hh.1.trans hh.2.symm))
    have tri : (∑ m, |countDecoder (n+1) m a-countDecoder (n+1) m b|) ≤
        (∑ m, |countDecoder (n+1) m a|)+(∑ m, |countDecoder (n+1) m b|) := by
      rw [←sum_add_distrib]
      exact sum_le_sum fun m _ => by simpa using abs_sub_le (countDecoder (n+1) m a) 0 (countDecoder (n+1) m b)
    unfold totalVariation
    rcases one with ha|hb
    · have hb := all_size n b
      rw [pow_succ] at hb
      linarith [nonzero_size n a ha]
    · have ha := all_size n a
      rw [pow_succ] at ha
      linarith [nonzero_size n b hb]

/-- With n+1 gates, the count table has sharp gain 4·5ⁿ for all real candidate bounds. -/
theorem count_inverse_gain (n : ℕ) (B : ℝ) :
    (∀ e : Fin (n+2) → ℝ, (∑ k,e k)=0 →
      totalVariation (decode (countDecoder (n+1)) e) 0 ≤ B*errorSize e) ↔ 4*5^n ≤ B := by
  by_cases hB : 0 ≤ B
  · exact gain_if_nonnegative n B hB
  have pos : 0 < 4*(5:ℝ)^n := by positivity
  constructor
  · intro h
    have zeroBound : ∀ e : Fin (n+2) → ℝ, (∑ k,e k)=0 →
        totalVariation (decode (countDecoder (n+1)) e) 0 ≤ 0*errorSize e := by
      intro e he
      exact (h e he).trans (mul_le_mul_of_nonneg_right (le_of_not_ge hB) (by
        unfold errorSize totalVariation
        positivity))
    exact (not_lt_of_ge ((gain_if_nonnegative n 0 le_rfl).mp zeroBound) pos).elim
  · intro h
    exact (hB (pos.le.trans h)).elim

end D5.S3.TotalVariation.HeightReuseCountReadout
