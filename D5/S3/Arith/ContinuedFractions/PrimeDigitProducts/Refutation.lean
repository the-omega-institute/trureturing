/- GID: D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Refutation
   generality: I
   mirror-B: D5/B/S3/Arith/ContinuedFractions/PrimeDigitProducts/Refutation
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: kind=numeric-reduction; basis=refutes=gid:D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Refutation.claim; result=D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Refutation.result; claim=D5/S3/Arith/ContinuedFractions/PrimeDigitProducts/Refutation.claim
   digest: Refute the literal normalization in González Robert et al., Problem 1. -/

import D5.S3.Arith.ContinuedFractions.PrimeDigitProducts.Digits
import D5.S3.Arith.ContinuedFractions.PrimeDigitProducts.Excursions
import D5.S3.Arith.ContinuedFractions.PrimeDigitProducts.MassDivergence
import D5.S3.Arith.ContinuedFractions.PrimeDigitProducts.UpperTail
import Mathlib.Data.Finset.Range

/-!
# Refute the literal normalization in González Robert et al., Problem 1
-/


section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace PrimeDigitProducts

/-- The existence statement printed in arXiv:2507.17167v1, §7.1, Problem 1. -/
def claim : Prop :=
  ∃ σ : ℕ → ℝ, (∀ n, 0 < σ n) ∧ ∃ c > 0,
    TendstoInMeasure unitLebesgue (fun n x => productSum n x / σ n) atTop (fun _ => c) ∧
    ∃ κ > 0, ∀ᵐ x ∂unitLebesgue,
      Tendsto (fun n => (productSum n x - digitMaximum n x) / σ n) atTop (𝓝 κ)

/-- A fixed upper quantile of the reference-scaled variables bounds every scale
with a positive constant limit in measure. -/
private theorem eventually_normalizer_le_of_tail_bound
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {S : ℕ → Ω → ℝ} {A σ : ℕ → ℝ} {d C : ℝ} {η : ℝ≥0∞}
    (hA : ∀ n, 0 < A n) (hσ : ∀ n, 0 < σ n) (hd : 0 < d) (hC : 0 ≤ C)
    (hη : 0 < η)
    (hTail : ∀ᶠ n in atTop, μ {x | C < S n x / A n} + η < μ Set.univ)
    (hWeak : TendstoInMeasure μ (fun n x => S n x / σ n) atTop (fun _ => d)) :
    ∀ᶠ n in atTop, σ n / A n ≤ 2 * C / d := by
  have hdist := (tendstoInMeasure_iff_dist.mp hWeak) (d / 2) (by positivity)
  filter_upwards [hTail, hdist.eventually_lt_const hη] with n hn hbad
  have hex : ∃ x, S n x / A n ≤ C ∧ dist (S n x / σ n) d < d / 2 := by
    by_contra hnone
    have hcover : Set.univ ⊆ {x | C < S n x / A n} ∪ {x | d / 2 ≤ dist (S n x / σ n) d} := by
      intro x _
      by_cases h : C < S n x / A n
      · exact Or.inl h
      · exact Or.inr (le_of_not_gt fun hx => hnone ⟨x, le_of_not_gt h, hx⟩)
    have hm := (measure_mono (μ := μ) hcover).trans (measure_union_le _ _)
    exact (not_lt_of_ge hm) ((add_le_add_right hbad.le _).trans_lt hn)
  obtain ⟨x, hxA, hxσ⟩ := hex
  rw [Real.dist_eq] at hxσ
  have hpos : d / 2 < S n x / σ n := by
    linarith [(abs_lt.mp hxσ).1]
  have hσS := (lt_div_iff₀ (hσ n)).mp hpos
  have hSA := (div_le_iff₀ (hA n)).mp hxA
  apply (div_le_iff₀ (hA n)).2
  have hmul : d * σ n ≤ 2 * C * A n := by linarith
  apply (le_of_mul_le_mul_left ?_ hd)
  calc
    d * σ n ≤ 2 * C * A n := hmul
    _ = d * (2 * C / d * A n) := by field_simp

end PrimeDigitProducts

end


section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace PrimeDigitProducts

private theorem selectedDigit_two_le {j : ℕ} {x : ℝ} (h : selectedDigit j x ≠ 0) :
    2 ≤ selectedDigit j x := by
  let a := ⌊(gauss^[j] x)⁻¹⌋₊
  change (if a.Prime then a else 0) ≠ 0 at h
  change 2 ≤ (if a.Prime then a else 0)
  by_cases ha : a.Prime
  · simpa [ha] using ha.two_le
  · exact (h (by simp [ha])).elim

/-- A positive new product is at least twice the possible increase in the
largest single prime-selected digit. -/
private theorem half_product_le_literal_trim_jump (j : ℕ) (x : ℝ)
    (h : 0 < adjacentProduct j x) :
    (adjacentProduct j x : ℝ) / 2 ≤
      (productSum (j + 1) x - digitMaximum (j + 1) x) -
        (productSum j x - digitMaximum j x) := by
  have hNext : 2 ≤ selectedDigit (j + 1) x :=
    selectedDigit_two_le fun hz => h.ne' (by simp [adjacentProduct, hz])
  have hsum : productSum (j + 1) x = productSum j x + (adjacentProduct j x : ℝ) :=
    Finset.sum_range_succ (fun i => (adjacentProduct i x : ℝ)) j
  have hmax : digitMaximum (j + 1) x = max (selectedDigit j x : ℝ) (digitMaximum j x) := by
    unfold digitMaximum
    rw [Finset.range_add_one, Finset.sup_insert]
    change ((max _ _ : ℕ) : ℝ) = _
    rw [Nat.cast_max]
  have hnon : 0 ≤ digitMaximum j x := Nat.cast_nonneg _
  have hd : digitMaximum (j + 1) x ≤ (selectedDigit j x : ℝ) + digitMaximum j x := by
    rw [hmax]
    exact max_le (le_add_of_nonneg_right hnon) (le_add_of_nonneg_left (Nat.cast_nonneg _))
  have hprod : (selectedDigit j x : ℝ) * 2 ≤ (adjacentProduct j x : ℝ) := by
    rw [adjacentProduct, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hNext) (Nat.cast_nonneg _)
  rw [hsum]
  linarith

/-- The printed existence statement already fails if large product excursions
and a fixed upper quantile of the normalized sum are known. -/
private theorem literal_refutation_of_tail_and_jumps
    {C : ℝ} {η : ℝ≥0∞} (hC : 0 ≤ C) (hη : 0 < η)
    (hTail : ∀ᶠ n in atTop, unitLebesgue {x | C < productSum n x / lawScale n} + η <
      unitLebesgue Set.univ)
    (hProduct : ∀ᵐ x ∂unitLebesgue, ∀ b : ℝ,
      ∃ᶠ j in atTop, b < (adjacentProduct j x : ℝ) / lawScale (j + 1)) :
    ¬ claim := by
  rintro ⟨σ, hσ, d, hd, hWeak, κ, hκpos, hκ⟩
  have hScale := eventually_normalizer_le_of_tail_bound lawScale_pos hσ hd hC hη hTail hWeak
  let : NeBot (ae unitLebesgue) := ae_neBot.2 unitLebesgue_ne_zero
  obtain ⟨x, hx, hxκ⟩ := (hProduct.and hκ).exists
  have ha := hxκ.eventually_const_lt hκpos
  have hb := hxκ.eventually_lt_const (lt_add_one κ)
  have hs := (tendsto_add_atTop_nat 1).eventually (hb.and hScale)
  have hB : 0 ≤ 2 * (κ + 1) * (2 * C / d) := by positivity
  obtain ⟨j, hlarge, hprev, hnext, hsnext⟩ :=
    ((hx (2 * (κ + 1) * (2 * C / d))).and_eventually (ha.and hs)).exists
  have hpositive := hB.trans_lt hlarge
  have hnat : 0 < adjacentProduct j x := by
    have hreal := (lt_div_iff₀ (lawScale_pos (j + 1))).mp hpositive
    rw [zero_mul] at hreal
    exact_mod_cast hreal
  have hjump := half_product_le_literal_trim_jump j x hnat
  have hprev' := (lt_div_iff₀ (hσ j)).mp hprev
  have hnext' := (div_lt_iff₀ (hσ (j + 1))).mp hnext
  have hsnext' := (div_le_iff₀ (lawScale_pos (j + 1))).mp hsnext
  have hlarge' := (lt_div_iff₀ (lawScale_pos (j + 1))).mp hlarge
  have ht := mul_le_mul_of_nonneg_left hsnext' (show 0 ≤ κ + 1 by positivity)
  rw [zero_mul] at hprev'
  nlinarith only [hjump, hprev', hnext', hlarge', ht]

end PrimeDigitProducts

end


section

open Filter MeasureTheory Topology
open scoped ENNReal

namespace PrimeDigitProducts

/-- The actual Gauss product threshold events supply the arbitrarily large
excursions if their mass series diverges at each positive integer level. -/
private theorem ae_literal_product_excursions_of_divergence
    (hdiv : ∀ m : ℕ, ¬ Summable (fun j => unitLebesgue.real
      (firstProductExceedance (((m : ℝ) + 1) * lawScale (2 * j + 1))))) :
    ∀ᵐ x ∂unitLebesgue, ∀ b : ℝ,
      ∃ᶠ j in atTop, b < (adjacentProduct j x : ℝ) / lawScale (j + 1) := by
  have h : ∀ᵐ x ∂unitLebesgue, ∀ m : ℕ, ∃ᶠ j in atTop,
      ((m : ℝ) + 1) * lawScale (2 * j + 1) < (adjacentProduct (2 * j) x : ℝ) :=
    ae_all_iff.2 fun m => ae_gauss_product_frequently_of_mass_divergence (hdiv m)
  filter_upwards [h] with x hx
  intro b
  obtain ⟨m, hm⟩ := exists_nat_gt b
  apply (tendsto_atTop_mono (fun j => show j ≤ 2 * j by omega) tendsto_id).frequently
  exact (hx m).mono fun j hj =>
    (hm.trans (lt_add_one (m : ℝ))).trans ((lt_div_iff₀ (lawScale_pos _)).mpr hj)

/-- A fixed tail bound and divergence of the exact threshold-event mass
series suffice for the literal negation. -/
private theorem literal_refutation_of_tail_and_mass_divergence
    {C : ℝ} {η : ℝ≥0∞} (hC : 0 ≤ C) (hη : 0 < η)
    (hTail : ∀ᶠ n in atTop, unitLebesgue {x | C < productSum n x / lawScale n} + η <
      unitLebesgue Set.univ)
    (hdiv : ∀ m : ℕ, ¬ Summable (fun j => unitLebesgue.real
      (firstProductExceedance (((m : ℝ) + 1) * lawScale (2 * j + 1))))) :
    ¬ claim :=
  literal_refutation_of_tail_and_jumps hC hη hTail
    (ae_literal_product_excursions_of_divergence hdiv)

theorem result : ¬ claim :=
  literal_refutation_of_tail_and_mass_divergence
    (C := 400) (η := ENNReal.ofReal (1 / 4 : ℝ))
    (by norm_num) (by positivity)
    literal_fixed_upper_tail actual_gauss_product_mass_divergence

end PrimeDigitProducts

end
