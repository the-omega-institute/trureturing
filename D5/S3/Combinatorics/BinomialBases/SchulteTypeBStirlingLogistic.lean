/- GID: D5/S3/Combinatorics/BinomialBases/SchulteTypeBStirlingLogistic
   generality: I
   mirror-B: D5/B/S3/Combinatorics/BinomialBases/SchulteTypeBStirlingLogistic
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Schulte's type-B Stirling identity, unique logistic series, and reduced rational pair. -/

/-
result
  proof_shape: content (Newton moments, dyadic induction, 2-adic valuation, and reduced pair)
  escape_witness: none
  admission_basis: open-problem-resolution (#23776; Proved)
Direct dependencies from frozen modules (GID; declaration statement_id):
  F1: D5/S1/Recurrence/Residue/IntegralEGFComposition.eCoeff
    sha256:4352a2872dd069de3ca054aab1c4950930a811b324435173c0e64781d46fc330
  F2: D5/S1/Recurrence/Residue/IntegralEGFComposition.eCoeff_zero
    sha256:69e1d2e22802c66151c2c3239fdceab9ab8a796d9f10d82c7366e4d57e790054
  F3: D5/S3/Combinatorics/BinomialBases/MonicAnnihilatorStirlingTransform.S
    sha256:325d1e01d26c6cca46042d0664a5f877764533d9567bd543b7bf80fe0315b2b2
  F4: D5/S3/Combinatorics/BinomialBases/MonicAnnihilatorStirlingTransform.T
    sha256:0c76071d71e5865d44956a9238f58b1b710f13e5dc067267c4f1823c2051835f
  F5: D5/S3/Combinatorics/BinomialBases/MonicAnnihilatorStirlingTransform.connection
    sha256:237bd73a67765da0552aeaf245e8913f1cae18bf8b26a6900740370e1c997393
  F6: D5/S3/Combinatorics/BinomialBases/MonicAnnihilatorStirlingTransform.newton
    sha256:ad797295e503c03ade1b24ac3ddbd04000b1294a854fe69bbe034355834bf688
  F7: D5/S3/Combinatorics/BinomialBases/SecondOrderStirlingTransform.pair
    sha256:0014b924de5ecb3ee4de39eacd21828ed78c0c20ab385fddec208a0401c1e8af
  F8: D5/S3/Combinatorics/BinomialBases/SecondOrderStirlingTransform.pair_monomial
    sha256:d7ca8e536fe06850ebb9d26470895fbe14cfc2ce212e53beed6bf1337cb8b882
  F9: D5/S3/Combinatorics/BinomialBases/SecondOrderStirlingTransform.pair_scalar
    sha256:07dd466cd30dd44c3e0c242709284e089d07c38d35d7fd93666ff741692fdc56
  F10: D5/S3/Combinatorics/BinomialBases/MonicAnnihilatorStirlingTransform.newton_zero_zero
    sha256:7d38d058b9d03a7e3d388385c69c7857bbb83dead639b10d3251fda05168f4a7
Per-declaration table: name | proof_shape | direct frozen dependencies | consumers.
All escape_witness fields are none; the module is admitted by its settling result.
  sourceDenominator | bind-only | none | claim,r_denominator_odd,source_normalization_odd,source_normalization,result
  IsSourceSeries | bind-only | none | claim,source_exists_unique,source_positive,source_shift_two,source_transform,r_recurrence,r_dyadic,source_bernoulli_series,r_bernoulli,r_padic_odd,r_denominator_odd,source_normalization_odd,source_normalization,result
  weightedSum | bind-only | F4 | claim,source_transform,result
  claim | bind-only | F4 | result
  source_exists_unique | bind-only | none | result
  source_positive | bind-only | none | source_shift_two,r_recurrence
  source_shift_two | bind-only | none | source_transform,source_bernoulli_series
  egfMoment | bind-only | none | egfMoment_exp_product,momentPair_shift_pow,egfMoment_exp,egfMoment_sub,egfMoment_two_mul,momentPair_X_pow,momentPair_difference,momentPair_newton,source_transform,egfMoment_add,r_recurrence
  egfMoment_exp_product | bind-only | none | momentPair_shift_pow,r_recurrence
  momentPair_shift_pow | bind-only | F7,F8 | momentPair_difference
  egfMoment_exp | bind-only | none | momentPair_difference,r_recurrence
  oddDoubleFactorial_succ | bind-only | none | newton_eval_two
  newton_shift_two | content | F6 | newton_difference
  newton_difference | content | F6 | momentPair_newton
  newton_eval_one | content | F6 | momentPair_newton
  newton_eval_two | content | F6 | momentPair_newton
  egfMoment_sub | bind-only | none | momentPair_difference
  egfMoment_two_mul | bind-only | none | momentPair_difference,r_recurrence,r_sourceCoefficient
  momentPair_X_pow | bind-only | F7,F8 | momentPair_difference,source_transform
  momentPair_difference | bind-only | F7,F8,F9 | momentPair_newton
  momentPair_newton | content | F6,F7,F8,F9 | source_transform
  source_transform | content | F1,F3,F4,F5,F6,F7,F8,F9,F10 | result
  egfMoment_add | bind-only | none | r_recurrence
  r_recurrence | bind-only | F1 | r_dyadic,source_normalization
  dyadicSubring | bind-only | none | r_dyadic,r_denominator_odd
  r_dyadic | content | F1 | r_denominator_odd
  source_bernoulli_series | bind-only | none | r_bernoulli
  r_bernoulli | bind-only | F1 | r_padic_odd,source_normalization
  r_sourceCoefficient | bind-only | F1 | source_normalization_odd,source_normalization
  odd_two_pow_sub_one_valuation | bind-only | none | r_padic_odd
  r_padic_odd | bind-only | F1 | r_denominator_odd
  r_denominator_odd | content | F1 | source_normalization_odd
  num_half_of_even_den | bind-only | none | source_normalization_odd
  source_normalization_odd | content | F1 | source_normalization
  source_normalization | content | F1,F2 | result
  result | content | F1,F2,F3,F4,F5,F6,F7,F8,F9,F10 | settling result
The factorial-coefficient expressions and the two-case source weight are inlined.
The defining factor has an inverse, and multiplication by it is injective.
Proofs use IntegralEGFComposition.eCoeff, the existing type-B owner T 1 2,
and newton_zero_zero to turn the left side of the Newton connection into X^n.
The private egfMoment acts on arbitrary fields, including complex coefficients.
The exact odd-index valuation and dyadicity give the reduced denominator.
Halving at odd indices preserves the signed numerator. Index zero has reduced
pair (1, 1), and positive even indices have reduced pair (0, 1).
-/

import D5.S3.Combinatorics.BinomialBases.MonicAnnihilatorStirlingTransform
import D5.S3.Combinatorics.BinomialBases.SecondOrderStirlingTransform
import D5.S1.Recurrence.Residue.IntegralEGFComposition
import Mathlib.NumberTheory.Bernoulli

namespace D5.S3.Combinatorics.BinomialBases.SchulteTypeBStirlingLogistic

open scoped BigOperators
open Polynomial
open D5.S3.Combinatorics.BinomialBases.SecondOrderStirlingTransform (pair pair_monomial pair_scalar)
open D5.S3.Combinatorics.BinomialBases.MonicAnnihilatorStirlingTransform
  (newton connection T newton_zero_zero)
open D5.S1.Recurrence.Residue.IntegralEGFComposition (eCoeff)

def sourceDenominator (n : ℕ) : ℕ := 2 ^ padicValNat 2 (n + 1)

def IsSourceSeries (L : PowerSeries ℚ) : Prop :=
  (1 + PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) * L = 1

noncomputable def weightedSum (n : ℕ) : ℂ :=
  ∑ k ∈ Finset.range (n + 1),
    (((match k with | 0 => 1 | j + 1 => Nat.doubleFactorial (2 * j + 1)) : ℕ) : ℂ) * T 1 2 n k * (-1 : ℂ) ^ k / (k + 1 : ℂ)

def claim : Prop :=
  (∃! L : PowerSeries ℚ, IsSourceSeries L) ∧
  ∀ L : PowerSeries ℚ, IsSourceSeries L →
    ∀ n : ℕ,
      weightedSum n = (((Nat.factorial n : ℚ) * PowerSeries.coeff n (2 * L) : ℚ) : ℂ) ∧
      (Nat.factorial n : ℚ) * PowerSeries.coeff n (2 * L) =
        ((((Nat.factorial n : ℚ) * PowerSeries.coeff n L).num : ℤ) : ℚ) /
          (sourceDenominator n : ℚ) ∧
      ((Nat.factorial n : ℚ) * PowerSeries.coeff n (2 * L)).num =
        ((Nat.factorial n : ℚ) * PowerSeries.coeff n L).num ∧
      ((Nat.factorial n : ℚ) * PowerSeries.coeff n (2 * L)).den = sourceDenominator n

private theorem source_exists_unique : ∃! L : PowerSeries ℚ, IsSourceSeries L := by
  let A : PowerSeries ℚ := 1 + PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)
  have hInv : A * A⁻¹ = 1 := by
    apply PowerSeries.mul_inv_cancel
    have hc : PowerSeries.constantCoeff (PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) = 1 := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale,
        PowerSeries.coeff_exp]
      norm_num
    simp [A, hc]
  refine ⟨A⁻¹, hInv, ?_⟩
  intro L hL
  change A * L = 1 at hL
  have hA : A ≠ 0 := by
    intro h
    simp [h] at hL
  exact mul_left_cancel₀ hA (hL.trans hInv.symm)

private theorem source_positive (L : PowerSeries ℚ) (hL : IsSourceSeries L) :
    (1 + PowerSeries.exp ℚ) * (2 * L) = 2 * PowerSeries.exp ℚ := by
  have he : PowerSeries.exp ℚ * PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ) = 1 := by
    simpa using (PowerSeries.exp_mul_exp_eq_exp_add (1 : ℚ) (-1))
  have h := congrArg (fun z : PowerSeries ℚ => PowerSeries.exp ℚ * z) hL
  change PowerSeries.exp ℚ * ((1 + PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) * L) = _ at h
  have hh : (1 + PowerSeries.exp ℚ) * L = PowerSeries.exp ℚ := by
    calc
      _ = (PowerSeries.exp ℚ + PowerSeries.exp ℚ *
          PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) * L := by rw [he]; ring
      _ = PowerSeries.exp ℚ * ((1 + PowerSeries.rescale (-1 : ℚ) (PowerSeries.exp ℚ)) * L) := by ring
      _ = PowerSeries.exp ℚ := by simpa using h
  calc
    _ = 2 * ((1 + PowerSeries.exp ℚ) * L) := by ring
    _ = _ := by rw [hh]

private theorem source_shift_two (L : PowerSeries ℚ) (hL : IsSourceSeries L) :
    (PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ) - 1) * (2 * L) =
      2 * (PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ) - PowerSeries.exp ℚ) := by
  have h := source_positive L hL
  have he : PowerSeries.rescale (2 : ℚ) (PowerSeries.exp ℚ) = PowerSeries.exp ℚ ^ 2 :=
    (PowerSeries.exp_pow_eq_rescale_exp 2).symm
  rw [he]
  calc
    _ = (PowerSeries.exp ℚ - 1) * ((1 + PowerSeries.exp ℚ) * (2 * L)) := by ring
    _ = (PowerSeries.exp ℚ - 1) * (2 * PowerSeries.exp ℚ) := by rw [h]
    _ = _ := by ring



variable {A : Type*} [Field A] [CharZero A]

private noncomputable def egfMoment (F : PowerSeries A) (n : ℕ) : A :=
  (n.factorial : A) * PowerSeries.coeff n F

private theorem egfMoment_exp_product (F : PowerSeries A) (a : A) (n : ℕ) :
    egfMoment (PowerSeries.rescale a (PowerSeries.exp A) * F) n =
      ∑ j ∈ Finset.range (n + 1),
        (n.choose j : A) * a ^ j * egfMoment F (n-j) := by
  rw [egfMoment, PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  rw [Nat.cast_choose A (by have := Finset.mem_range.mp hj; omega)]
  simp only [egfMoment, map_div₀, map_one, map_natCast]
  have hjf : (j.factorial : A) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero j
  have hnjf : ((n-j).factorial : A) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-j)
  field_simp

private theorem momentPair_shift_pow (F : PowerSeries ℂ) (a : ℂ) (n : ℕ) :
    (pair (egfMoment F) 0) ((C a + X) ^ n) =
      egfMoment (PowerSeries.rescale a (PowerSeries.exp ℂ) * F) n := by
  rw [egfMoment_exp_product, add_pow, map_sum]
  apply Finset.sum_congr rfl
  intro j hj
  have hp : C a ^ j * (X : Polynomial ℂ) ^ (n-j) * (n.choose j : Polynomial ℂ) =
      C (a ^ j * (n.choose j : ℂ)) * X ^ (n-j) := by
    rw [show (n.choose j : Polynomial ℂ) = C (n.choose j : ℂ) by simp, ← C_pow, C_mul]
    ring
  rw [hp]
  change pair (egfMoment F) 0 _ = _
  rw [pair_monomial]
  simp only [Nat.add_zero]
  ring

private theorem egfMoment_exp (a : A) (n : ℕ) :
    egfMoment (PowerSeries.rescale a (PowerSeries.exp A)) n = a ^ n := by
  simp only [egfMoment, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  simp only [map_div₀, map_one, map_natCast]
  have hn : (n.factorial : A) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp

private theorem oddDoubleFactorial_succ (k : ℕ) :
    Nat.doubleFactorial (2 * k + 1) = (2*k+1)*((match k with | 0 => 1 | j + 1 => Nat.doubleFactorial (2 * j + 1)) : ℕ) := by
  cases k with
  | zero => norm_num [Nat.doubleFactorial]
  | succ k =>
    change Nat.doubleFactorial (2*(k+1)+1) =
      (2*(k+1)+1)*Nat.doubleFactorial (2*k+1)
    rw [show 2*(k+1)+1 = (2*k+1)+2 by omega, Nat.doubleFactorial_add_two]

private theorem newton_shift_two (k : ℕ) :
    (newton 1 2 (k+1)).comp (X+C 2) = (X+C 1)*newton 1 2 k := by
  induction k with
  | zero =>
    simp [newton, C_ofNat]
    ring
  | succ k ih =>
    rw [newton, mul_comp, ih]
    simp only [sub_comp, X_comp, C_comp]
    rw [newton]
    simp only [Nat.cast_add, Nat.cast_one, C_add, C_mul, C_1, C_ofNat]
    ring

private theorem newton_difference (k : ℕ) :
    (newton 1 2 (k+1)).comp (X+C 2) - newton 1 2 (k+1) =
      C (2*(k+1 : ℂ)) * newton 1 2 k := by
  rw [newton_shift_two, newton]
  simp only [C_add, C_mul, C_1, C_ofNat]
  ring

private theorem newton_eval_one (k : ℕ) : (newton 1 2 (k+1)).eval 1 = 0 := by
  induction k with
  | zero => simp [newton]
  | succ k ih => rw [newton, eval_mul, ih, zero_mul]

private theorem newton_eval_two (k : ℕ) :
    (newton 1 2 (k+1)).eval 2 = (-1 : ℂ)^k * (((match k with | 0 => 1 | j + 1 => Nat.doubleFactorial (2 * j + 1)) : ℕ) : ℂ) := by
  induction k with
  | zero => norm_num [newton, Nat.doubleFactorial]
  | succ k ih =>
    rw [newton, eval_mul, ih]
    dsimp only
    rw [oddDoubleFactorial_succ k]
    simp only [eval_sub, eval_X, eval_C, Nat.cast_add, Nat.cast_mul, Nat.cast_one, pow_succ]
    ring

private theorem egfMoment_sub {B : Type*} [Field B] (F G : PowerSeries B) (n : ℕ) :
    egfMoment (F-G) n = egfMoment F n - egfMoment G n := by
  simp only [egfMoment, map_sub]
  ring

private theorem egfMoment_two_mul {B : Type*} [Field B] (F : PowerSeries B) (n : ℕ) :
    egfMoment (2*F) n = 2*egfMoment F n := by
  simp only [egfMoment, PowerSeries.coeff_ofNat_mul]
  ring

private theorem momentPair_X_pow (F : PowerSeries ℂ) (n : ℕ) :
    (pair (egfMoment F) 0) (X^n) = egfMoment F n := by
  simpa using pair_monomial (egfMoment F) 0 n 1

private theorem momentPair_difference (F : PowerSeries ℂ)
    (hF : (PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ)-1)*F =
      2*(PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ)-PowerSeries.exp ℂ))
    (p : Polynomial ℂ) :
    (pair (egfMoment F) 0) (p.comp (X+C 2)-p) = 2*(p.eval 2-p.eval 1) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [add_comp, show p.comp (X+C 2)+q.comp (X+C 2)-(p+q) =
      (p.comp (X+C 2)-p)+(q.comp (X+C 2)-q) by ring, map_add, hp, hq]
    simp only [eval_add]
    ring
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial]
    have he : (C a*X^n).comp (X+C 2)-(C a*X^n) =
        C a*((C 2+X)^n-X^n) := by simp only [mul_comp, C_comp, pow_comp, X_comp]; ring
    rw [he]
    change pair (egfMoment F) 0 _ = _
    rw [pair_scalar]
    rw [map_sub, momentPair_shift_pow, momentPair_X_pow]
    have hh := congrArg (fun G : PowerSeries ℂ => egfMoment G n) hF
    rw [sub_mul, one_mul, egfMoment_sub, egfMoment_two_mul, egfMoment_sub,
      egfMoment_exp] at hh
    have hexp : egfMoment (PowerSeries.exp ℂ) n = 1 := by
      simpa using egfMoment_exp (1 : ℂ) n
    rw [hexp] at hh
    rw [hh]
    simp only [eval_mul, eval_C, eval_pow, eval_X, one_pow]
    ring

private theorem momentPair_newton (F : PowerSeries ℂ)
    (hF : (PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ)-1)*F =
      2*(PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ)-PowerSeries.exp ℂ)) (k : ℕ) :
    (pair (egfMoment F) 0) (newton 1 2 k) =
      (((match k with | 0 => 1 | j + 1 => Nat.doubleFactorial (2 * j + 1)) : ℕ) : ℂ)*(-1 : ℂ)^k/(k+1 : ℂ) := by
  have h := momentPair_difference F hF (newton 1 2 (k+1))
  rw [newton_difference, newton_eval_two, newton_eval_one, sub_zero] at h
  change pair (egfMoment F) 0 _ = _ at h
  rw [pair_scalar] at h
  change (2*(k+1 : ℂ))*(pair (egfMoment F) 0) (newton 1 2 k) = _ at h
  have hk : (k+1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
  apply (eq_div_iff hk).mpr
  linear_combination h/2

private theorem source_transform (L : PowerSeries ℚ) (hL : IsSourceSeries L) (n : ℕ) :
    weightedSum n = ((eCoeff (2 * L) n) : ℂ) := by
  let F := PowerSeries.map (Rat.castHom ℂ) (2*L)
  have hF : (PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ)-1)*F =
      2*(PowerSeries.rescale (2 : ℂ) (PowerSeries.exp ℂ)-PowerSeries.exp ℂ) := by
    have h := congrArg (PowerSeries.map (Rat.castHom ℂ)) (source_shift_two L hL)
    simpa only [map_mul, map_sub, map_ofNat, map_one, ← PowerSeries.rescale_map,
      PowerSeries.map_exp, Rat.cast_ofNat, F] using h
  have hc := congrArg ((pair (egfMoment F) 0)) (connection 0 2 1 n)
  rw [newton_zero_zero n, momentPair_X_pow, map_sum] at hc
  have hm : egfMoment F n = ((eCoeff (2 * L) n) : ℂ) := by
    simp only [egfMoment, F, eCoeff, PowerSeries.coeff_map, Rat.cast_mul, Rat.cast_natCast]
    rfl
  rw [hm] at hc
  change (∑ k ∈ Finset.range (n+1),
    (((match k with | 0 => 1 | j + 1 => Nat.doubleFactorial (2 * j + 1)) : ℕ) : ℂ)*T 1 2 n k*(-1 : ℂ)^k/(k+1 : ℂ)) = _
  rw [hc]
  apply Finset.sum_congr rfl
  intro k hk
  rw [pair_scalar]
  rw [momentPair_newton F hF k]
  change _ = T 1 2 n k * _
  ring

private theorem egfMoment_add {B : Type*} [Field B] (F G : PowerSeries B) (n : ℕ) :
    egfMoment (F+G) n = egfMoment F n + egfMoment G n := by
  simp only [egfMoment, map_add]
  ring

private theorem r_recurrence (L : PowerSeries ℚ) (hL : IsSourceSeries L) (n : ℕ) :
    (eCoeff (2 * L) n) = 1 - (1/2 : ℚ) *
      ∑ j ∈ Finset.range n, (n.choose (j+1) : ℚ) * (eCoeff (2 * L) (n-(j+1))) := by
  have hp : (2*L) + PowerSeries.rescale (1 : ℚ) (PowerSeries.exp ℚ)*(2*L) =
      2*PowerSeries.rescale (1 : ℚ) (PowerSeries.exp ℚ) := by
    simpa [add_mul] using source_positive L hL
  have hh := congrArg (fun G : PowerSeries ℚ => egfMoment G n) hp
  rw [egfMoment_add, egfMoment_two_mul
    (PowerSeries.rescale (1 : ℚ) (PowerSeries.exp ℚ)) n,
    egfMoment_exp, egfMoment_exp_product] at hh
  simp only [one_pow, mul_one] at hh
  change (eCoeff (2 * L) n) + ∑ j ∈ Finset.range (n+1), (n.choose j : ℚ)*(eCoeff (2 * L) (n-j)) = 2 at hh
  rw [Finset.sum_range_succ'] at hh
  simp only [Nat.choose_zero_right, Nat.cast_one, Nat.sub_zero, one_mul] at hh
  linear_combination hh/2

private noncomputable def dyadicSubring : Subring ℚ where
  carrier := {q | ∃ k : ℕ, q.den = 2^k}
  zero_mem' := ⟨0, by norm_num⟩
  one_mem' := ⟨0, by norm_num⟩
  neg_mem' := by
    intro q hq
    obtain ⟨k,hk⟩ := hq
    exact ⟨k, by simpa only [Rat.neg_den] using hk⟩
  add_mem' := by
    intro q r hq hr
    obtain ⟨i,hi⟩ := hq
    obtain ⟨j,hj⟩ := hr
    have hd : (q+r).den ∣ 2^(i+j) := by
      simpa only [hi,hj,pow_add] using Rat.add_den_dvd q r
    obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    exact ⟨k,hk⟩
  mul_mem' := by
    intro q r hq hr
    obtain ⟨i,hi⟩ := hq
    obtain ⟨j,hj⟩ := hr
    have hd : (q*r).den ∣ 2^(i+j) := by
      simpa only [hi,hj,pow_add] using Rat.mul_den_dvd q r
    obtain ⟨k,_,hk⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
    exact ⟨k,hk⟩

private theorem r_dyadic (L : PowerSeries ℚ) (hL : IsSourceSeries L) (n : ℕ) :
    (eCoeff (2 * L) n) ∈ dyadicSubring := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rw [r_recurrence L hL n]
    apply dyadicSubring.sub_mem dyadicSubring.one_mem
    apply dyadicSubring.mul_mem
    · exact ⟨1, by norm_num⟩
    · apply dyadicSubring.sum_mem
      intro j hj
      have hc : (n.choose (j+1) : ℚ) ∈ dyadicSubring :=
        natCast_mem dyadicSubring (n.choose (j+1))
      apply dyadicSubring.mul_mem hc
      apply ih
      have hjn := Finset.mem_range.mp hj
      omega

private theorem source_bernoulli_series (L : PowerSeries ℚ) (hL : IsSourceSeries L) :
    PowerSeries.X*(2*L) = 2*PowerSeries.X - 2*bernoulliPowerSeries ℚ +
      2*PowerSeries.rescale (2 : ℚ) (bernoulliPowerSeries ℚ) := by
  let E := PowerSeries.exp ℚ
  let B := bernoulliPowerSeries ℚ
  let B2 := PowerSeries.rescale (2 : ℚ) B
  have he : PowerSeries.rescale (2 : ℚ) E = E^2 :=
    (PowerSeries.exp_pow_eq_rescale_exp 2).symm
  have hB : B*(E-1) = PowerSeries.X := bernoulliPowerSeries_mul_exp_sub_one ℚ
  have hB2 : B2*(E^2-1) = 2*PowerSeries.X := by
    have hh := congrArg (PowerSeries.rescale (2 : ℚ))
      (bernoulliPowerSeries_mul_exp_sub_one ℚ)
    simpa only [map_mul, map_sub, map_one, PowerSeries.rescale_X, he, map_ofNat, E, B, B2] using hh
  have hb : B*(E^2-1) = PowerSeries.X*(E+1) := by
    calc
      _ = (B*(E-1))*(E+1) := by ring
      _ = _ := by rw [hB]
  have hs := source_shift_two L hL
  change (PowerSeries.rescale (2 : ℚ) E-1)*(2*L) =
    2*(PowerSeries.rescale (2 : ℚ) E-E) at hs
  rw [he] at hs
  have hc : PowerSeries.coeff 1 (E^2-1) = (2 : ℚ) := by
    rw [← he]
    norm_num [E, PowerSeries.coeff_rescale, PowerSeries.coeff_exp]
  have hd : E^2-1 ≠ 0 := by
    intro hz
    have hh := congrArg (PowerSeries.coeff 1) hz
    rw [hc, map_zero] at hh
    norm_num at hh
  apply mul_right_cancel₀ hd
  change (PowerSeries.X*(2*L))*(E^2-1) = (2*PowerSeries.X-2*B+2*B2)*(E^2-1)
  calc
    _ = PowerSeries.X*((E^2-1)*(2*L)) := by ring
    _ = PowerSeries.X*(2*(E^2-E)) := by rw [hs]
    _ = 2*PowerSeries.X*(E^2-1)-2*(B*(E^2-1))+2*(B2*(E^2-1)) := by
      rw [hb,hB2]
      ring
    _ = _ := by ring

private theorem r_bernoulli (L : PowerSeries ℚ) (hL : IsSourceSeries L) (n : ℕ) (hn : 0<n) :
    (eCoeff (2 * L) n) = 2*((2 : ℚ)^(n+1)-1)*bernoulli (n+1)/(n+1 : ℚ) := by
  have hh := congrArg (PowerSeries.coeff (n+1)) (source_bernoulli_series L hL)
  simp only [PowerSeries.coeff_succ_X_mul, map_add, map_sub,
    PowerSeries.coeff_ofNat_mul, PowerSeries.coeff_rescale,
    bernoulliPowerSeries, PowerSeries.coeff_mk, PowerSeries.coeff_X] at hh
  simp only [show n+1 ≠ 1 by omega, ite_false, Algebra.algebraMap_self_apply] at hh
  simp only [eCoeff, PowerSeries.coeff_ofNat_mul]
  rw [hh]
  simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hf : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hnq : (n+1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  field_simp
  ring

private theorem r_sourceCoefficient (L : PowerSeries ℚ) (n : ℕ) :
    (eCoeff (2 * L) n) = 2*(eCoeff L n) := by
  exact egfMoment_two_mul L n

private theorem odd_two_pow_sub_one_valuation (m : ℕ) (hm : m ≠ 0) :
    padicValRat 2 ((2 : ℚ)^m-1) = 0 := by
  have hd : (2 : ℤ) ∣ (2 : ℤ)^m := dvd_pow_self 2 hm
  have hnot : ¬(2 : ℤ) ∣ (2 : ℤ)^m-1 := by
    intro h
    have hh : (2 : ℤ) ∣ 1 := by
      exact (Int.dvd_iff_dvd_of_dvd_sub h).mp hd
    norm_num at hh
  have hv := padicValInt.eq_zero_of_not_dvd hnot
  have hc : (((2 : ℤ)^m-1 : ℤ) : ℚ) = (2 : ℚ)^m-1 := by push_cast; rfl
  rw [←hc, padicValRat.of_int]
  exact_mod_cast hv

private theorem r_padic_odd (L : PowerSeries ℚ) (hL : IsSourceSeries L) (n : ℕ) (hn : Odd n) :
    padicValRat 2 ((eCoeff (2 * L) n)) = -(padicValNat 2 (n+1) : ℤ) := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hnpos : 0<n := by exact Odd.pos hn
  have hneven : Even (n+1) := hn.add_one
  obtain ⟨k,hk⟩ := hneven
  have hindex : n+1 = 2*k := by omega
  have hkpos : 0<k := by omega
  have hb : padicValRat 2 (bernoulli (n+1)) = -1 := by
    rw [hindex]
    exact Bernoulli.padicValRat_bernoulli hkpos (by norm_num)
  have hbne : bernoulli (n+1) ≠ 0 := by
    intro hz
    rw [hz,padicValRat.zero] at hb
    norm_num at hb
  have hp : (2 : ℚ)^(n+1)-1 ≠ 0 := by
    have hlt : (1 : ℚ)<2^(n+1) := one_lt_pow₀ (by norm_num) (by omega)
    linarith
  have hnp : (n+1 : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  rw [r_bernoulli L hL n hnpos]
  rw [padicValRat.div (mul_ne_zero (mul_ne_zero (by norm_num) hp) hbne) hnp,
    padicValRat.mul (mul_ne_zero (by norm_num) hp) hbne,
    padicValRat.mul (by norm_num) hp, hb,
    odd_two_pow_sub_one_valuation (n+1) (by omega)]
  have ht : padicValRat 2 (2 : ℚ) = 1 := by
    simpa only [Nat.cast_ofNat] using (padicValRat.self (p:=2) (by norm_num))
  have hnat : padicValRat 2 (n+1 : ℚ) = (padicValNat 2 (n+1) : ℤ) := by
    simpa only [Nat.cast_add, Nat.cast_one] using (padicValRat.of_nat (p:=2) (n:=n+1))
  rw [ht,hnat]
  ring

private theorem r_denominator_odd (L : PowerSeries ℚ) (hL : IsSourceSeries L)
    (n : ℕ) (hn : Odd n) : ((eCoeff (2 * L) n)).den = sourceDenominator n := by
  let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hv := r_padic_odd L hL n hn
  have hdiv : 2 ∣ n+1 := even_iff_two_dvd.mp hn.add_one
  have hvpos : 0<padicValNat 2 (n+1) := by
    have := one_le_padicValNat_of_dvd (by omega : n+1 ≠ 0) hdiv
    omega
  have hdy := r_dyadic L hL n
  change ∃ k : ℕ, ((eCoeff (2 * L) n)).den = 2^k at hdy
  obtain ⟨k,hk⟩ := hdy
  have hdval : padicValNat 2 ((eCoeff (2 * L) n)).den = padicValNat 2 (n+1) := by
    rw [padicValRat_def] at hv
    rcases Rat.num_or_den_zero_padicVal ((eCoeff (2 * L) n)) Nat.prime_two with hnum | hden
    · rw [hnum] at hv
      omega
    · rw [hden] at hv
      omega
  rw [hk,padicValNat.prime_pow] at hdval
  simp [sourceDenominator, hk, hdval]

private theorem num_half_of_even_den (q : ℚ) (hden : 2 ∣ q.den) : (q/2).num = q.num := by
  have hnum : ¬2 ∣ q.num.natAbs := by
    intro hnum
    exact Nat.not_coprime_of_dvd_of_dvd (by decide) hnum hden q.reduced
  have hc2 : q.num.natAbs.Coprime 2 :=
    (Nat.prime_two.coprime_iff_not_dvd.mpr hnum).symm
  have hc : q.num.natAbs.Coprime (2*q.den) := hc2.mul_right q.reduced
  have hq : q/2 = (q.num : ℚ)/((2*q.den : ℕ) : ℚ) := by
    calc
      _ = ((q.num : ℚ)/(q.den : ℚ))/2 := by rw [q.num_div_den]
      _ = _ := by push_cast; ring
  have hp : 0 < ((2*q.den : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos (by decide) q.den_pos
  have hh := Rat.num_div_eq_of_coprime (a:=q.num) (b:=((2*q.den : ℕ) : ℤ)) hp
    (by simpa only [Int.natAbs_natCast] using hc)
  simpa only [Int.cast_natCast,←hq] using hh

private theorem source_normalization_odd (L : PowerSeries ℚ) (hL : IsSourceSeries L)
    (n : ℕ) (hn : Odd n) :
    eCoeff (2 * L) n = ((eCoeff L n).num : ℚ) / (sourceDenominator n : ℚ) ∧
    (eCoeff (2 * L) n).num = (eCoeff L n).num ∧
    (eCoeff (2 * L) n).den = sourceDenominator n := by
  have hd := r_denominator_odd L hL n hn
  have hvpos : 0<padicValNat 2 (n+1) := by
    let : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hdiv : 2 ∣ n+1 := even_iff_two_dvd.mp hn.add_one
    have := one_le_padicValNat_of_dvd (by omega : n+1 ≠ 0) hdiv
    omega
  have hden : 2 ∣ ((eCoeff (2 * L) n)).den := by
    rw [hd,sourceDenominator]
    exact dvd_pow_self 2 (by omega)
  have hsrc : (eCoeff L n) = (eCoeff (2 * L) n)/2 := by
    have h := r_sourceCoefficient L n
    linarith
  have hnum : (eCoeff (2 * L) n).num = (eCoeff L n).num := by
    rw [hsrc, num_half_of_even_den _ hden]
  refine ⟨?_, hnum, hd⟩
  rw [← hnum, ← hd]
  exact (eCoeff (2 * L) n).num_div_den.symm

private theorem source_normalization (L : PowerSeries ℚ) (hL : IsSourceSeries L) (n : ℕ) :
    eCoeff (2 * L) n = ((eCoeff L n).num : ℚ) / (sourceDenominator n : ℚ) ∧
    (eCoeff (2 * L) n).num = (eCoeff L n).num ∧
    (eCoeff (2 * L) n).den = sourceDenominator n := by
  by_cases hn0 : n=0
  · subst n
    have hr : (eCoeff (2 * L) 0) = 1 := by simpa using r_recurrence L hL 0
    have hc : (eCoeff L 0) = (1/2 : ℚ) := by
      have hh := r_sourceCoefficient L 0
      rw [hr] at hh
      linarith
    norm_num [sourceDenominator,hc,hr]
  · rcases Nat.even_or_odd n with hn | hn
    · have hr : (eCoeff (2 * L) n) = 0 := by
        rw [r_bernoulli L hL n (by omega),
          bernoulli_eq_zero_of_odd hn.add_one (by omega),mul_zero,zero_div]
      have hc : (eCoeff L n) = 0 := by
        have hh := r_sourceCoefficient L n
        rw [hr] at hh
        linarith
      have hval := padicValNat.eq_zero_of_not_dvd hn.add_one.not_two_dvd_nat
      simp only [hr, hc, Rat.num_zero, Rat.den_zero, Int.cast_zero, zero_div,
        sourceDenominator, hval, pow_zero, eq_self, and_self]
    · exact source_normalization_odd L hL n hn

theorem result : claim := by
  refine ⟨source_exists_unique,?_⟩
  intro L hL n
  exact ⟨source_transform L hL n,source_normalization L hL n⟩

end D5.S3.Combinatorics.BinomialBases.SchulteTypeBStirlingLogistic
