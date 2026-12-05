/- GID: D5/S3/Quantum/Analysis/RefinedBMV/SingularFourth/ZeroSpectrumBinding
   generality: G
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact identification of the five polynomial coefficient tables. -/

import D5.S3.Quantum.Analysis.RefinedBMV.SingularFourth.ZeroSpectrumFormula
import D5.S3.Quantum.Analysis.RefinedBMV.ThreeSpectrum.QuarticPacking

/-! Mixed-radix identity check for the five coefficient tables.
The bounded expansion and coefficient injectivity come from the quartic proof.
The fourth and fifth exponents of the shared sparse terms are zero here. -/

open scoped BigOperators
open Polynomial

namespace RefinedBMV.DividedDifference.SparseExpansion

open RefinedBMV.ZeroSpectrum

private instance (a b : Exponents) : Decidable (a.bounded b) := by
  unfold Exponents.bounded
  infer_instance

private def rawFormula (k : SignPolynomial) : BoundedExpansion :=
  scaledFormula k
    (BoundedExpansion.single ⟨1, 0, 0, 0, 0⟩ 1)
    (BoundedExpansion.single ⟨0, 1, 0, 0, 0⟩ 1)
    (BoundedExpansion.single ⟨0, 0, 1, 0, 0⟩ 1)

section Semantics

variable {R : Type*} [CommRing R] (p x y u v : R)

private theorem eval_rawFormula (k : SignPolynomial) :
    (rawFormula k).eval p x y 1 1 = scaledFormula k p x y := by
  have h1 : (1 : BoundedExpansion).eval p x y 1 1 = 1 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using eval_bounded_nat p x y (1 : R) (1 : R) 1
  have h2 : (2 : BoundedExpansion).eval p x y 1 1 = 2 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using eval_bounded_nat p x y (1 : R) (1 : R) 2
  have h3 : (3 : BoundedExpansion).eval p x y 1 1 = 3 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using eval_bounded_nat p x y (1 : R) (1 : R) 3
  have h4 : (4 : BoundedExpansion).eval p x y 1 1 = 4 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using eval_bounded_nat p x y (1 : R) (1 : R) 4
  have h6 : (6 : BoundedExpansion).eval p x y 1 1 = 6 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using eval_bounded_nat p x y (1 : R) (1 : R) 6
  have h8 : (8 : BoundedExpansion).eval p x y 1 1 = 8 := by
    simpa only [Nat.cast_one, Nat.cast_ofNat] using eval_bounded_nat p x y (1 : R) (1 : R) 8
  cases k <;> simp only [rawFormula, scaledFormula, eval_bounded_add, eval_bounded_sub,
    eval_bounded_mul, eval_bounded_pow, eval_bounded_single, h1, h2, h3, h4, h6, h8,
    Int.cast_one, pow_zero, pow_one, one_mul, mul_one]

end Semantics

private def Exponents.index (e : Exponents) : ℕ := e.p + 8*e.x + 64*e.y

private def Exponents.decode (i : ℕ) : Exponents := ⟨i % 8, i / 8 % 8, i / 64, 0, 0⟩

private def radixBounds : Exponents := ⟨7, 7, 32, 0, 0⟩

private theorem Exponents.decode_index (e : Exponents) (h : e.bounded radixBounds) :
    decode e.index = e := by
  rcases e with ⟨d, x, y, u, v⟩
  simp only [bounded, radixBounds] at h
  simp only [decode, index]
  congr 1 <;> omega

private noncomputable def packedPolynomial (ts : List Term) : ℤ[X] :=
  (ts.map fun t => monomial t.exponents.index t.coefficient).sum

private theorem packedPolynomial_coeff_bound (ts : List Term) (i : ℕ) :
    |(packedPolynomial ts).coeff i| ≤ coeffMass ts := by
  induction ts with
  | nil => simp [packedPolynomial, coeffMass]
  | cons t ts ih =>
    change |(monomial t.exponents.index t.coefficient + packedPolynomial ts).coeff i| ≤
      |t.coefficient| + coeffMass ts
    rw [coeff_add]
    refine (abs_add_le _ _).trans (add_le_add ?_ ih)
    rw [coeff_monomial]
    split <;> simp

private theorem eval_packedPolynomial (ts : List Term) (b : ℤ) :
    (packedPolynomial ts).eval b = evalTerms b (b^8) (b^64) 1 1 ts := by
  induction ts with
  | nil => simp [packedPolynomial, evalTerms]
  | cons t ts ih =>
    change (monomial t.exponents.index t.coefficient + packedPolynomial ts).eval b =
      t.eval b (b^8) (b^64) 1 1 + evalTerms b (b^8) (b^64) 1 1 ts
    rw [eval_add, eval_monomial, ih]
    congr 1
    simp only [Term.eval, Int.cast_id, Exponents.index, pow_add, pow_mul, one_pow, mul_one,
      mul_assoc]

private theorem eval_unpackedPolynomial {R : Type*} [CommRing R] (p x y u v : R)
    (ts : List Term) (h : ∀ t ∈ ts, t.exponents.bounded radixBounds) :
    (packedPolynomial ts).sum (fun i c => (Term.mk (Exponents.decode i) c).eval p x y u v) =
      evalTerms p x y u v ts := by
  induction ts with
  | nil => simp [packedPolynomial, evalTerms]
  | cons t ts ih =>
    change (monomial t.exponents.index t.coefficient + packedPolynomial ts).sum _ = _
    rw [sum_add_index _ _ _ (by simp [Term.eval]) (by simp [Term.eval, add_mul]),
      sum_monomial_index _ _ (by simp [Term.eval]), ih (fun u hu => h u (by simp [hu])),
      Exponents.decode_index _ (h t (by simp))]
    rfl

private def tableTerms (m : ℤ) (gs : List RefinedBMV.ZeroSpectrum.Group) : List Term :=
  gs.flatMap fun g => g.coefficients.map fun a =>
    ⟨⟨a.1, g.bPower, g.yPower, 0, 0⟩, m*a.2⟩

private theorem eval_groupTerms {R : Type*} [CommRing R] (m : ℤ)
    (g : RefinedBMV.ZeroSpectrum.Group) (x b y : R) :
    evalTerms x b y 1 1
      (g.coefficients.map fun a => Term.mk ⟨a.1,g.bPower,g.yPower,0,0⟩ (m*a.2)) =
      (m : R) * g.eval x b y := by
  simp only [evalTerms, List.map_map, Function.comp_def, RefinedBMV.ZeroSpectrum.Group.eval, RefinedBMV.ZeroSpectrum.Group.weight]
  simp only [← List.sum_map_mul_right, ← List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  rintro ⟨d,c⟩ _
  simp only [Term.eval, Int.cast_mul, pow_zero, mul_one]
  ring

private theorem eval_tableTerms {R : Type*} [CommRing R] (m : ℤ)
    (gs : List RefinedBMV.ZeroSpectrum.Group) (x b y : R) :
    evalTerms x b y 1 1 (tableTerms m gs) = (m : R) * evalGroups x b y gs := by
  induction gs with
  | nil => simp [tableTerms, evalTerms, evalGroups]
  | cons g gs ih =>
    change evalTerms x b y 1 1
      ((g.coefficients.map fun a => Term.mk ⟨a.1,g.bPower,g.yPower,0,0⟩ (m*a.2)) ++
        tableTerms m gs) = (m : R) * (g.eval x b y + evalGroups x b y gs)
    unfold evalTerms
    rw [List.map_append, List.sum_append]
    change evalTerms x b y 1 1 _ + evalTerms x b y 1 1 (tableTerms m gs) = _
    rw [eval_groupTerms, ih, mul_add]

private def table (k : SignPolynomial) : List Term :=
  tableTerms (k.multiplier : ℤ) k.groups

private def fits (t : Term) : Bool := decide (t.exponents.bounded radixBounds)

private def radix : ℤ := 2^32

-- The bound on the raw expression uses only the degree and mass fields.
set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem raw_bounds (k : SignPolynomial) :
    (rawFormula k).degree.bounded radixBounds ∧ (rawFormula k).mass ≤ 300000000 := by
  cases k <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
private theorem table_bounds (k : SignPolynomial) :
    (table k).all fits = true ∧ coeffMass (table k) ≤ 90000000 := by
  cases k <;> decide +kernel

set_option maxRecDepth 50000 in
set_option maxHeartbeats 0 in
set_option exponentiation.threshold 50000 in
/-- The group powers are evaluated once per rate by evalGroups. This equality
checks the complete scaled sparse coefficient table against the factored expression. -/
private theorem packed_identity (k : SignPolynomial) :
    (k.multiplier : ℤ) * evalGroups radix (radix^8) (radix^64) k.groups =
      scaledFormula k radix (radix^8) (radix^64) := by
  cases k <;> decide +kernel

theorem zeroSpectrum_matches_scaled (k : SignPolynomial) (x b y : ℝ) :
    (k.multiplier : ℝ) * evalGroups x b y k.groups = scaledFormula k x b y := by
  have ht : ∀ t ∈ table k, t.exponents.bounded radixBounds := by
    intro t hm
    simpa only [fits, decide_eq_true_eq] using
      List.all_eq_true.mp (table_bounds k).1 t hm
  have hr : ∀ t ∈ (rawFormula k).terms, t.exponents.bounded radixBounds :=
    fun t h => Exponents.bounded_trans ((rawFormula k).term_bound t h) (raw_bounds k).1
  have hrawMass := (rawFormula k).mass_bound.trans (raw_bounds k).2
  have hsmall (i : ℕ) :
      |(packedPolynomial (table k) - packedPolynomial (rawFormula k).terms).coeff i| < radix := by
    rw [coeff_sub]
    calc
      _ ≤ |(packedPolynomial (table k)).coeff i| +
          |(packedPolynomial (rawFormula k).terms).coeff i| := by
            simpa only [sub_eq_add_neg, abs_neg] using
              abs_add_le ((packedPolynomial (table k)).coeff i)
                (-((packedPolynomial (rawFormula k).terms).coeff i))
      _ ≤ 90000000 + 300000000 :=
        add_le_add ((packedPolynomial_coeff_bound _ _).trans (table_bounds k).2)
          ((packedPolynomial_coeff_bound _ _).trans hrawMass)
      _ < radix := by decide +kernel
  have he :
      (packedPolynomial (table k)).eval radix =
        (packedPolynomial (rawFormula k).terms).eval radix := by
    rw [eval_packedPolynomial, eval_packedPolynomial]
    change evalTerms radix (radix^8) (radix^64) 1 1 (tableTerms (k.multiplier : ℤ) k.groups) =
      (rawFormula k).eval radix (radix^8) (radix^64) 1 1
    rw [eval_tableTerms, eval_rawFormula]
    exact_mod_cast packed_identity k
  have hpack := eq_of_bounded_packed_eval (b := radix) (by decide +kernel) hsmall he
  have h := congrArg (fun P : ℤ[X] => P.sum
    (fun i c => (Term.mk (Exponents.decode i) c).eval x b y (1 : ℝ) 1)) hpack
  rw [eval_unpackedPolynomial x b y 1 1 _ ht,
    eval_unpackedPolynomial x b y 1 1 _ hr] at h
  change evalTerms x b y 1 1 (tableTerms (k.multiplier : ℤ) k.groups) =
    (rawFormula k).eval x b y 1 1 at h
  rw [eval_tableTerms, eval_rawFormula] at h
  simpa only [Int.cast_natCast] using h

/-- Evaluation of each original denominator-cleared table is exactly the
corresponding closed polynomial, uniformly in its three real variables. -/
theorem zeroSpectrum_matches_closed (k : SignPolynomial) (p b y : ℝ) :
    evalGroups (p-1) b y k.groups = (k.denominator : ℝ) * k.closed p b y := by
  have h := zeroSpectrum_matches_scaled k (p-1) b y
  rw [scaledFormula_eq] at h
  have hm : (k.multiplier : ℝ) ≠ 0 := by cases k <;> norm_num [SignPolynomial.multiplier]
  apply mul_left_cancel₀ hm
  simpa only [mul_assoc] using h

end RefinedBMV.DividedDifference.SparseExpansion
