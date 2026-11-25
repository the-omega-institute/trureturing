/- GID: D5/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinSixRowSeries
   generality: I
   mirror-B: D5/B/S3/Combinatorics/TraceAvoidingArrays/Recurrence/HardinSixRowSeries
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact formal series of the literal six-row Hardin array count. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179Ladder
import D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc

/-! The width-one edgeless term and finite residue determine the exact six-row series. -/

set_option Elab.async false

open scoped BigOperators Polynomial
namespace D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinSixRowSeries

open D5.S3.Observer.Separation.BooleanRankThreeK4 (beta)
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport
  (rowMajor orderedGraph stripGraph literalStrip literalEquiv)
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179Ladder (a)
open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179PairTransfer (L)
attribute [local irreducible] a L
open private literal_card normal_iff from
  D5.S3.Combinatorics.TraceAvoidingArrays.HardinA233179Ladder
open private rowMajor_val forward from
  D5.S3.Combinatorics.TraceAvoidingArrays.HardinThinGraphTransport
open private total_identity from
  D5.S3.Combinatorics.TraceAvoidingArrays.HardinGraphNormalization

private theorem actualNormal (k : ℕ) (A : Fin 6 × Fin (k+1) → Fin 6) :
    HardinGraphNormalization.Normal (A ∘ (rowMajor 5 k).symm) ↔
      A (0,0) = 0 ∧ HardinA233179Ladder.normal A := by
  have hz : (rowMajor 5 k).symm 0 = (0,0) := by
    apply (rowMajor 5 k).injective
    simp only [Equiv.apply_symm_apply]
    apply Fin.ext
    simp [rowMajor_val]
  have earlier (p q : Fin 6 × Fin (k+1)) :
      rowMajor 5 k q < rowMajor 5 k p ↔
        q.1.val * (k+1) + q.2.val < p.1.val * (k+1) + p.2.val := by
    simp only [Fin.lt_def, rowMajor_val, Nat.add_comm, Nat.mul_comm]
  have prior (p : Fin 6 × Fin (k+1)) (c : Fin 6) :
      (∃ j, j < rowMajor 5 k p ∧ A ((rowMajor 5 k).symm j) = c) ↔
      ∃ q, q.1.val * (k+1) + q.2.val < p.1.val * (k+1) + p.2.val ∧ A q = c := by
    constructor
    · rintro ⟨j, hj, hc⟩
      exact ⟨(rowMajor 5 k).symm j, (earlier p _).mp (by simpa using hj), hc⟩
    · rintro ⟨q, hq, hc⟩
      exact ⟨rowMajor 5 k q, (earlier p q).mpr hq, by simpa using hc⟩
  simp only [HardinGraphNormalization.Normal, HardinA233175PairStrip.good_iff,
    Function.comp_apply, hz, Bool.false_eq_true, false_or, HardinA233179Ladder.normal]
  constructor
  · rintro ⟨h0, h⟩
    exact ⟨h0, fun p => by simpa only [Equiv.symm_apply_apply, prior] using h (rowMajor 5 k p)⟩
  · rintro ⟨h0, h⟩
    refine ⟨h0, ?_⟩
    intro j
    obtain ⟨p, rfl⟩ := (rowMajor 5 k).surjective j
    simpa only [Equiv.symm_apply_apply, prior] using h p

private theorem edgeless (h : ℕ) : orderedGraph true h 0 = ⊥ := by
  ext i j
  simp [orderedGraph, stripGraph, forward]

private theorem actual_width_one : a 1 = Nat.card (literalStrip true 5 0) := by
  rw [literal_card (by decide : 0 < 1), Nat.card_congr (literalEquiv true 5 0)]
  let E := (rowMajor 5 0).arrowCongr (Equiv.refl (Fin 6))
  apply Nat.card_congr (E.subtypeEquiv ?_)
  intro A
  have proper : HardinA233179PairTransfer.Proper (beta ∘ A) := by
    intro j hj
    have h := j.isLt
    omega
  change (HardinA233179PairTransfer.Proper (beta ∘ A) ∧ A (0, 0) = 0 ∧ _) ↔
    HardinGraphNormalization.Normal (A ∘ (rowMajor 5 0).symm) ∧
    ∀ i j, (orderedGraph true 5 0).Adj i j →
      A ((rowMajor 5 0).symm i) ≠ A ((rowMajor 5 0).symm j) ∧
      (A ((rowMajor 5 0).symm i)).val + (A ((rowMajor 5 0).symm j)).val ≠ 5
  rw [actualNormal, ← normal_iff, edgeless]
  simp [proper]

private theorem edgeless_colours (h q : ℕ) :
    Nat.card ((⊥ : SimpleGraph (Fin h)).Coloring (Fin q)) = q^h := by
  let e : ((⊥ : SimpleGraph (Fin h)).Coloring (Fin q)) ≃ (Fin h → Fin q) :=
    { toFun := fun f i => f i
      invFun := fun f => SimpleGraph.Coloring.mk f (by simp)
      left_inv := fun f => DFunLike.ext _ _ (fun _ => rfl)
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e]
  simp [Nat.card_eq_fintype_card]

private theorem width_one (h : ℕ) :
    48 * Nat.card (literalStrip true h 0) = 6^(h+1) + 3*4^(h+1) + 15*2^(h+1) := by
  rw [Nat.card_congr (literalEquiv true h 0)]
  have hc (q : ℕ) : Nat.card ((orderedGraph true h 0).Coloring (Fin q)) = q^(h+1) := by
    rw [edgeless]
    simpa using edgeless_colours (h * (0 + 1) + 0 + 1) q
  rw [total_identity, hc, hc, hc]
  simp only [Nat.mul_one, Nat.add_zero, mul_add]
  calc
    _ = (2^(h+1) * 3^(h+1)) + 3*(2^(h+1) * 2^(h+1)) + 15*2^(h+1) := by ring
    _ = _ := by rw [← mul_pow, ← mul_pow]; rfl

private theorem width_one_value : a 1 = 1248 := by
  have h := width_one 5
  rw [← actual_width_one] at h
  apply mul_left_cancel₀ (show (48 : ℕ) ≠ 0 by decide)
  convert h using 1 <;> norm_num

-- Replace the width-zero convention explicitly in the integer series.
private def literalCoefficients (n : ℕ) : ℤ := if n = 0 then 0 else a n

private def normalized (n : ℕ) : ℤ :=
  if n = 0 then 0 else if n = 1 then 936 else (L n : ℤ) + 6

private abbrev lags (j : Fin 24) : ℤ :=
  HardinA233179PairTransfer.coefficients j.rev

private def numeratorCoefficients : Fin 26 → ℤ := ![0, 936, -5088, -83304, 263214, 2175108, -5145426,
  -23138070, 53133882, 111863904, -292206522, -225606702, 823430316, 104406570,
  -1226356254, 236624820, 1000188192, -361101846, -449345922, 201432990,
  107989830, -52135680, -12870528, 6171630, 580770, -267300]

private theorem coefficient_scaling (n : ℕ) :
    48 * literalCoefficients n = 64^n * normalized n := by
  by_cases h0 : n = 0
  · subst n
    simp [literalCoefficients, normalized]
  by_cases h1 : n = 1
  · subst n
    norm_num [literalCoefficients, normalized, width_one_value]
  simpa [literalCoefficients, normalized, h0, h1]
    using HardinA233179Ladder.counting_bridge (n := n) (by omega)

private def residual (c : Fin 24 → ℤ) (u : ℕ → ℤ) (n : ℕ) : ℤ :=
  u n - ∑ j : Fin 24, if j.val+1 ≤ n then c j * u (n-(j.val+1)) else 0

private theorem residual_scaling (n : ℕ) :
    48 * residual (fun j => 64^(j.val+1) * lags j) literalCoefficients n =
      64^n * residual lags normalized n := by
  rw [residual, residual, mul_sub, mul_sub, coefficient_scaling, Finset.mul_sum, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  split_ifs with hj
  · rw [mul_left_comm, coefficient_scaling]
    have hp : (64 : ℤ) ^ (j.val+1) * 64^(n-(j.val+1)) = 64^n := by
      rw [← pow_add, Nat.add_sub_of_le hj]
    rw [← hp]
    ring
  · simp

private def initialL : Fin 26 → ℤ :=
  ![1458, 23346, 235824, 2986152, 33994188, 409408542, 4791504648, 56948232390, 671408641884,
    7950212281224, 93923210426688, 1110971521842576, 13132515793768920, 155290791915166218,
    1835954950424998884, 21708106678579996182, 256660237490505696204, 3034643594159596884672,
    35879810376487028900160, 424224888649277811420648, 5015800426651629427544760,
    59304188625218088516497046, 701180686835907546543927912, 8290387169164139913131170926,
    98021089474277074253102673060, 1158948987790395127011466558572]

private def finiteNormalized (n : ℕ) : ℤ :=
  if n = 0 then 0 else if n = 1 then 936 else
    if hi : n-2 < 26 then initialL ⟨n-2, hi⟩ + 6 else 0

private theorem normalized_finite (n : ℕ) (hn : n < 28) : normalized n = finiteNormalized n := by
  by_cases h0 : n = 0
  · simp [normalized, finiteNormalized, h0]
  by_cases h1 : n = 1
  · simp [normalized, finiteNormalized, h1]
  have hi : n-2 < 26 := by omega
  have hs : n - 2 + 2 = n := Nat.sub_add_cancel (by omega)
  have h := HardinA233179PairTransfer.initial_values ⟨n-2, hi⟩
  simp only [hs] at h
  simp only [normalized, finiteNormalized, h0, h1, hi, ↓reduceIte, ↓reduceDIte]
  exact congrArg (· + 6) h

set_option maxRecDepth 20000 in
private theorem finite_convolutions (n : Fin 26) :
    residual lags finiteNormalized n.val = numeratorCoefficients n := by
  have table : ∀ k : Fin 26, residual lags finiteNormalized k.val = numeratorCoefficients k := by
    decide +kernel
  exact table n

private theorem numerator_low (n : Fin 26) : residual lags normalized n.val = numeratorCoefficients n := by
  trans residual lags finiteNormalized n.val
  · have hn : n.val < 28 := Nat.lt_trans n.isLt (by decide)
    rw [residual, residual, normalized_finite _ hn]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by
      rw [normalized_finite (n.val-(j.val+1)) (lt_of_le_of_lt (Nat.sub_le ..) hn)]
  · exact finite_convolutions n

private theorem numerator_tail (n : ℕ) (hn : 26 ≤ n) : residual lags normalized n = 0 := by
  have hs : residual (fun j : Fin 24 => 64^(j.val+1) * lags j) literalCoefficients n = 0 := by
    obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 26 := ⟨n-26, (Nat.sub_add_cancel hn).symm⟩
    have hm (j : Fin 24) : j.val+1 ≤ m+26 ∧ m+26-(j.val+1) ≠ 0 := by
      have := j.isLt
      omega
    rw [residual, sub_eq_zero]
    have hn0 : m+26 ≠ 0 := by omega
    simp only [fun j => (hm j).1, fun j => (hm j).2, ite_true, literalCoefficients,
      hn0, ite_false]
    have hindex (j : Fin 24) : m+26-(j.val+1) = m+(25-j.val) := by
      have := j.isLt
      omega
    simp only [hindex]
    norm_num [lags, HardinA233179PairTransfer.coefficients, Fin.sum_univ_succ, Fin.rev]
    have recurrence := HardinA233179Ladder.result m
    linear_combination recurrence
  have h := residual_scaling n
  rw [hs, mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ (by decide))

open PowerSeries (C X coeff mk rescale constantCoeff)

/-- The source recurrence polynomial before rescaling the series variable. -/
noncomputable def denominator : Polynomial ℚ :=
  1 - ∑ j : Fin 24, Polynomial.monomial (j.val+1) (lags j : ℚ)

/-- The source numerator before rescaling the series variable by 64. -/
def numerator : Polynomial ℚ := Polynomial.ofFn 26 (fun j => (numeratorCoefficients j : ℚ))

private def B : PowerSeries ℚ := mk (fun n => (normalized n : ℚ))

/-- The six-row literal coefficient with zero constant term. -/
def literalCoefficient (n : ℕ) : ℚ := (literalCoefficients n : ℚ)

private def A : PowerSeries ℚ := mk literalCoefficient

private theorem q_series :
    (denominator : PowerSeries ℚ) = 1 - ∑ j : Fin 24, C (lags j : ℚ) * X^(j.val+1) := by
  change Polynomial.coeToPowerSeries.ringHom denominator = _
  rw [denominator, map_sub, map_one, map_sum]
  simp only [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_monomial,
    PowerSeries.monomial_eq_C_mul_X_pow]

private theorem convolution (n : ℕ) :
    coeff n ((denominator : PowerSeries ℚ) * B) = (residual lags normalized n : ℚ) := by
  rw [q_series, sub_mul, one_mul, Finset.sum_mul, map_sub, map_sum]
  simp only [B, PowerSeries.coeff_mk, residual, Int.cast_sub, Int.cast_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_mk]
  split_ifs <;> simp

private theorem numerator_identity : (denominator : PowerSeries ℚ) * B = numerator := by
  ext n
  rw [convolution, Polynomial.coeff_coe, numerator]
  by_cases hn : n < 26
  · rw [Polynomial.ofFn_coeff_eq_val_of_lt _ hn]
    exact_mod_cast numerator_low ⟨n, hn⟩
  · rw [Polynomial.ofFn_coeff_eq_zero_of_ge _ (Nat.le_of_not_lt hn),
      numerator_tail n (Nat.le_of_not_lt hn)]
    simp

private theorem denominator_constant :
    constantCoeff (C (48 : ℚ) * rescale 64 denominator) = 48 := by
  have hq : constantCoeff (denominator : PowerSeries ℚ) = 1 := by
    rw [q_series]
    simp
  rw [map_mul, PowerSeries.constantCoeff_C, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_rescale, pow_zero, one_mul, PowerSeries.coeff_zero_eq_constantCoeff_apply, hq]
  norm_num

private theorem rational_series :
    A = rescale 64 numerator * (C (48 : ℚ) * rescale 64 denominator)⁻¹ := by
  have hD : constantCoeff (C (48 : ℚ) * rescale 64 denominator) ≠ 0 := by
    rw [denominator_constant]
    norm_num
  refine (PowerSeries.eq_mul_inv_iff_mul_eq (φ₁ := A) (φ₂ := rescale 64 numerator) hD).mpr ?_
  have scale : C (48 : ℚ) * A = rescale 64 B := by
    ext n
    simp only [PowerSeries.coeff_C_mul, A, B, literalCoefficient, PowerSeries.coeff_mk,
      PowerSeries.coeff_rescale]
    exact_mod_cast coefficient_scaling n
  calc
    A * (C (48 : ℚ) * rescale 64 denominator) = rescale 64 (B * (denominator : PowerSeries ℚ)) := by
      rw [← mul_assoc, mul_comm A, scale, map_mul]
    _ = rescale 64 numerator := by rw [mul_comm, numerator_identity]

/-- The exact rational generating function for the positive-width six-row counts. -/
theorem rational_coefficients (n : ℕ) :
    literalCoefficient n =
      coeff n (rescale 64 numerator * (C (48 : ℚ) * rescale 64 denominator)⁻¹) := by
  rw [← rational_series]
  exact (PowerSeries.coeff_mk _ _).symm


end D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinSixRowSeries
