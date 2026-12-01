import Mathlib.Analysis.Complex.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic

/-! Newton approximation and an exact product remainder for reciprocal samples. -/

open scoped BigOperators

namespace WeilReciprocalSampleRemainder

private def factor (pole z node : ℂ) : ℂ := pole * (z - node) / (1 - pole * node)

private def productFactors (pole z : ℂ) (nodes : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∏ j ∈ Finset.range n, factor pole z (nodes j)

def approximation (pole z : ℂ) (nodes : ℕ → ℂ) (n : ℕ) : ℂ :=
  ∑ j ∈ Finset.range n, productFactors pole z nodes j / (1 - pole * nodes j)

private theorem expansion (pole z : ℂ) (nodes : ℕ → ℂ) (n : ℕ)
    (hz : 1 - pole * z ≠ 0) (hnodes : ∀ j < n, 1 - pole * nodes j ≠ 0) :
    1 / (1 - pole * z) =
      approximation pole z nodes n + productFactors pole z nodes n / (1 - pole * z) := by
  induction n with
  | zero => simp [approximation, productFactors]
  | succ n ih =>
    have hnode := hnodes n (Nat.lt_succ_self n)
    let P := productFactors pole z nodes n
    calc
      _ = approximation pole z nodes n + P / (1 - pole * z) :=
        ih (fun j hj => hnodes j (hj.trans (Nat.lt_succ_self n)))
      _ = _ := by
        simp only [approximation, productFactors, Finset.sum_range_succ, Finset.prod_range_succ,
          factor, P]
        generalize hprod : (∏ j ∈ Finset.range n, pole * (z - nodes j) / (1 - pole * nodes j)) = p
        field_simp [hnode, hz]
        ring

private theorem denominator_bound (pole z : ℂ) {R d : ℝ}
    (hR : 0 ≤ R) (hp : ‖pole‖ ≤ R) (hz : ‖z‖ ≤ d) :
    1 - R * d ≤ ‖1 - pole * z‖ := by
  have h := norm_sub_norm_le (1 : ℂ) (pole * z)
  rw [norm_one, norm_mul] at h
  exact (sub_le_sub_left (mul_le_mul hp hz (norm_nonneg _) hR) 1).trans h

/-- Uniform complex interpolation error from samples lying near the reciprocal origin.
The estimate applies to \(z\) off the real axis as well as to the supplied sample nodes. -/
theorem norm_error_le (pole z : ℂ) (nodes : ℕ → ℂ) (n : ℕ)
    {R d e : ℝ} (hR : 0 ≤ R) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hp : ‖pole‖ ≤ R) (hz : ‖z‖ ≤ e) (hn : ∀ j < n, ‖nodes j‖ ≤ d)
    (hrd : R * d < 1) (hre : R * e < 1) :
    ‖1 / (1 - pole * z) - approximation pole z nodes n‖ ≤
      (R * (e + d) / (1 - R * d)) ^ n / (1 - R * e) := by
  have hden := denominator_bound pole z hR hp hz
  have hnode (j : ℕ) (hj : j < n) :=
    denominator_bound pole (nodes j) hR hp (hn j hj)
  have hz₀ : 1 - pole * z ≠ 0 :=
    norm_pos_iff.1 ((sub_pos.mpr hre).trans_le hden)
  have hnodes₀ (j : ℕ) (hj : j < n) : 1 - pole * nodes j ≠ 0 :=
    norm_pos_iff.1 ((sub_pos.mpr hrd).trans_le (hnode j hj))
  have hrest : 1 / (1 - pole * z) - approximation pole z nodes n =
      productFactors pole z nodes n / (1 - pole * z) := by
    rw [expansion pole z nodes n hz₀ hnodes₀, add_sub_cancel_left]
  have hfac (j : ℕ) (hj : j ∈ Finset.range n) :
      ‖factor pole z (nodes j)‖ ≤ R * (e + d) / (1 - R * d) := by
    rw [factor, norm_div, norm_mul]
    have hj' := Finset.mem_range.mp hj
    have hs : ‖z - nodes j‖ ≤ e + d :=
      (norm_sub_le _ _).trans (add_le_add hz (hn j hj'))
    exact div_le_div₀ (mul_nonneg hR (add_nonneg he hd))
      (mul_le_mul hp hs (norm_nonneg _) hR) (sub_pos.mpr hrd) (hnode j hj')
  have hprod : ‖productFactors pole z nodes n‖ ≤ (R * (e + d) / (1 - R * d)) ^ n := by
    rw [productFactors, norm_prod]
    simpa only [Finset.prod_const, Finset.card_range] using
      (Finset.prod_le_prod (s := Finset.range n) (fun j _ => norm_nonneg (factor pole z (nodes j))) hfac)
  rw [hrest, norm_div]
  exact div_le_div₀ (pow_nonneg (div_nonneg (mul_nonneg hR (add_nonneg he hd))
      (sub_nonneg.mpr hrd.le)) n) hprod (sub_pos.mpr hre) hden

/-- Aggregating the reciprocal interpolation keeps the same product error
times the \(\ell^1\) mass of the head coefficients. -/
theorem head_norm_error_le {ι : Type*} (head : Finset ι) (pole coeff : ι → ℂ)
    (z : ℂ) (nodes : ℕ → ℂ) (n : ℕ) {R d e : ℝ}
    (hR : 0 ≤ R) (hd : 0 ≤ d) (he : 0 ≤ e)
    (hp : ∀ i ∈ head, ‖pole i‖ ≤ R) (hz : ‖z‖ ≤ e) (hn : ∀ j < n, ‖nodes j‖ ≤ d)
    (hrd : R * d < 1) (hre : R * e < 1) :
    ‖(∑ i ∈ head, coeff i * (1 / (1 - pole i * z))) -
      (∑ i ∈ head, coeff i * approximation (pole i) z nodes n)‖ ≤
    (∑ i ∈ head, ‖coeff i‖) *
      ((R * (e + d) / (1 - R * d)) ^ n / (1 - R * e)) := by
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum (fun i hi => by
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left
      (norm_error_le (pole i) z nodes n hR hd he (hp i hi) hz hn hrd hre) (norm_nonneg _))

end WeilReciprocalSampleRemainder
