module

public import OmegaBuild.Commands
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FieldSimp

/-!
Omega original.

Jacobi–Trudi evaluation of the full triangular raising-operator expansion.
-/

compile_only_with_mathlib

@[expose] public section

set_option autoImplicit false

open scoped BigOperators
open Finset Polynomial

namespace Omega.RaisingOperatorDeterminant

/-- Reciprocal factorial with the negative-index convention for complete functions. -/
def reciprocalFactorial (z : ℤ) : ℚ :=
  if z < 0 then 0 else (z.toNat.factorial : ℚ)⁻¹

private theorem reciprocalFactorial_sub (n j : ℕ) :
    reciprocalFactorial ((n : ℤ) - j) =
      (n.factorial : ℚ)⁻¹ * (n.descFactorial j : ℚ) := by
  by_cases h : j ≤ n
  · have hn : ¬ (n : ℤ) - j < 0 := by omega
    rw [reciprocalFactorial, ite_eq_right hn, Int.toNat_sub]
    have hh := congrArg (fun x : ℕ => (x : ℚ)) (Nat.factorial_mul_descFactorial h)
    push_cast at hh
    have hf (a : ℕ) : (a.factorial : ℚ) ≠ 0 := by positivity
    field_simp [hf]
    exact hh.symm
  · have hn : (n : ℤ) - j < 0 := by omega
    rw [reciprocalFactorial, ite_eq_left hn, Nat.descFactorial_of_lt (by omega), Nat.cast_zero, mul_zero]

/-- The factorial Jacobi–Trudi determinant for a constant row sequence. -/
theorem reciprocalFactorial_det (t w : ℕ) :
    (Matrix.of fun a b : Fin t => reciprocalFactorial ((w : ℤ) + a.val - b.val)).det =
      (∏ a : Fin t, ((w + a.val).factorial : ℚ)⁻¹) *
        (∏ a : Fin t, ∏ b ∈ Ioi a, ((b.val : ℚ) - a.val)) := by
  let v (a : Fin t) : ℚ := (w + a.val : ℕ)
  let p (b : Fin t) := descPochhammer ℚ b.val
  let A := Matrix.of fun a b => (p b).eval (v a)
  have hA : A.det = (Matrix.vandermonde v).det :=
    (Matrix.det_eval_matrixOfPolynomials_eq_det_vandermonde v p
      (fun a => descPochhammer_natDegree ℚ a.val)
      (fun a => monic_descPochhammer ℚ a.val)).symm
  have hentries :
      (Matrix.of fun a b : Fin t => reciprocalFactorial ((w : ℤ) + a.val - b.val)) =
        Matrix.of (fun a b => ((w + a.val).factorial : ℚ)⁻¹ * A a b) := by
    ext a b
    change reciprocalFactorial ((w : ℤ) + a.val - b.val) =
      _ * (descPochhammer ℚ b.val).eval ((w + a.val : ℕ) : ℚ)
    rw [descPochhammer_eval_eq_descFactorial]
    simpa only [Nat.cast_add] using reciprocalFactorial_sub (w + a.val) b.val
  rw [hentries, Matrix.det_mul_column, hA, Matrix.det_vandermonde]
  simp only [v, Nat.cast_add, add_sub_add_left_eq_sub]

private abbrev Exponents (t : ℕ) := Fin t → ℤ
private abbrev Laurent (R : Type*) [Semiring R] (t : ℕ) := AddMonoidAlgebra R (Exponents t)

variable {R : Type*} [CommRing R]

private noncomputable def variableMonomial {t : ℕ} (i : Fin t) : Laurent R t :=
  AddMonoidAlgebra.single (Pi.single i 1) 1

private noncomputable def monomialEval {t : ℕ} (f : ℤ → R) (row : Fin t → ℤ) : Laurent R t →+ R :=
  AddMonoidAlgebra.liftNC (AddMonoidHom.id R)
    (fun e => ∏ a : Fin t, f (row a + e.toAdd a - a.val))

/-- The row pairs of the full triangular raising operator. -/
def upperPairs (t : ℕ) : Finset (Fin t × Fin t) :=
  univ.filter fun p => p.1 < p.2

private theorem sum_coordinate {ι : Type*} {t : ℕ} (s : Finset ι) (f : ι → Fin t) (a : Fin t) :
    (∑ x ∈ s, (Pi.single (f x) 1 : Exponents t)) a =
      ((s.filter fun x => f x = a).card : ℤ) := by
  simp only [Finset.sum_apply, Pi.single_apply, eq_comm (a := a), Finset.sum_filter,
    Finset.card_eq_sum_ones, Nat.cast_sum, apply_ite (fun n : ℕ => (n : ℤ)),
    Nat.cast_one, Nat.cast_zero]

private theorem upperPairs_second_card {t : ℕ} (a : Fin t) :
    ((upperPairs t).filter fun p => p.2 = a).card = a.val := by
  have h : (upperPairs t).filter (fun p => p.2 = a) =
      (Iio a).map ⟨fun b => (b, a), fun b c e => congrArg Prod.fst e⟩ := by
    ext ⟨b,c⟩
    simp only [upperPairs, mem_filter, mem_univ, true_and, mem_map, mem_Iio]
    constructor
    · rintro ⟨h, rfl⟩
      exact ⟨b, h, rfl⟩
    · rintro ⟨d, h, e⟩
      change (d, a) = (b, c) at e
      cases e
      exact ⟨h, rfl⟩
  rw [h, card_map, Fin.card_Iio]

private theorem eval_vandermonde_product (f : ℤ → R) {t : ℕ} (row : Fin t → ℤ) :
    monomialEval f row (∏ p ∈ upperPairs t, (variableMonomial p.2 - variableMonomial p.1)) =
      ∑ U ∈ (upperPairs t).powerset, (-1 : R) ^ U.card *
        ∏ a : Fin t, f
          (row a + ((U.filter fun p => p.1 = a).card : ℤ) -
            ((U.filter fun p => p.2 = a).card : ℤ)) := by
  classical
  rw [Finset.prod_sub, map_sum]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hsub := Finset.mem_powerset.mp hU
  have hd (a : Fin t) :
      (((upperPairs t \ U).filter fun p => p.2 = a).card : ℤ) =
        a.val - ((U.filter fun p => p.2 = a).card : ℤ) := by
    have heq : ((upperPairs t \ U).filter fun p => p.2 = a) =
        ((upperPairs t).filter fun p => p.2 = a) \ (U.filter fun p => p.2 = a) := by
      ext p
      simp only [mem_filter, mem_sdiff]
      tauto
    rw [heq, Finset.card_sdiff_of_subset (Finset.filter_subset_filter _ hsub),
      Nat.cast_sub (Finset.card_le_card (Finset.filter_subset_filter _ hsub)),
      upperPairs_second_card]
  have hsign (u : ℕ) :
      (-1 : Laurent R t) ^ u = AddMonoidAlgebra.single 0 ((-1 : R) ^ u) := by
    let C : R →+* Laurent R t := AddMonoidAlgebra.singleZeroRingHom
    change (-1 : Laurent R t) ^ u = C ((-1 : R) ^ u)
    rw [map_pow, map_neg, map_one]
  rw [hsign]
  simp only [variableMonomial, AddMonoidAlgebra.prod_single, Finset.prod_const_one,
    AddMonoidAlgebra.single_mul_single, zero_add, mul_one, monomialEval,
    AddMonoidAlgebra.liftNC_single, AddMonoidHom.id_apply]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  congr 1
  change row a +
    ((∑ p ∈ upperPairs t \ U, (Pi.single p.2 1 : Exponents t)) +
      (∑ p ∈ U, (Pi.single p.1 1 : Exponents t))) a - a.val = _
  simp only [Pi.add_apply, sum_coordinate, hd]
  ring

private theorem eval_vandermonde_det (f : ℤ → R) {t : ℕ} (row : Fin t → ℤ) :
    monomialEval f row (Matrix.vandermonde (variableMonomial (t := t))).det =
      (Matrix.of fun a b : Fin t => f (row a + b.val - a.val)).det := by
  classical
  rw [← Matrix.det_transpose (Matrix.vandermonde _), ← Matrix.det_transpose (Matrix.of _),
    Matrix.det_apply, Matrix.det_apply, map_sum]
  refine Finset.sum_congr rfl fun σ _ => ?_
  simp only [Matrix.transpose_apply, Matrix.vandermonde_apply, Matrix.of_apply, variableMonomial,
    AddMonoidAlgebra.single_pow, one_pow, AddMonoidAlgebra.prod_single, Finset.prod_const_one,
    Units.smul_def, map_zsmul, monomialEval, AddMonoidAlgebra.liftNC_single,
    AddMonoidHom.id_apply, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun a _ => ?_
  congr 1
  change row a + (∑ i : Fin t, (σ i).val • (Pi.single i 1 : Exponents t)) a - a.val = _
  simp [Finset.sum_apply, Pi.single_apply, nsmul_eq_mul]

/-- The full triangular raising expansion evaluates to Jacobi–Trudi for arbitrary
integer row indices. Choosing a pair raises its first row and lowers its second. -/
theorem allPairs_rows_eq_det (f : ℤ → R) {t : ℕ} (row : Fin t → ℤ) :
    (∑ U ∈ (upperPairs t).powerset, (-1 : R) ^ U.card *
        ∏ a : Fin t, f
          (row a + ((U.filter fun p => p.1 = a).card : ℤ) -
            ((U.filter fun p => p.2 = a).card : ℤ))) =
      (Matrix.of fun a b : Fin t => f (row a + b.val - a.val)).det := by
  classical
  rw [← eval_vandermonde_product, ← eval_vandermonde_det, Matrix.det_vandermonde]
  congr 1
  rw [upperPairs, Finset.prod_filter, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Finset.prod_filter]
  congr 1
  ext j
  simp

/-- The constant-row case, written as the transposed Jacobi–Trudi determinant. -/
theorem allPairs_eq_det (f : ℤ → R) (t w : ℕ) :
    (∑ U ∈ (upperPairs t).powerset, (-1 : R) ^ U.card *
        ∏ a : Fin t, f
          ((w : ℤ) + ((U.filter fun p => p.1 = a).card : ℤ) -
            ((U.filter fun p => p.2 = a).card : ℤ))) =
      (Matrix.of fun a b : Fin t => f ((w : ℤ) + a.val - b.val)).det := by
  rw [allPairs_rows_eq_det f (fun _ => (w : ℤ))]
  exact (Matrix.det_transpose _).symm

end Omega.RaisingOperatorDeterminant
