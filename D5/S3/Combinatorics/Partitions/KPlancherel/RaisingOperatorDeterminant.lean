/- GID: D5/S3/Combinatorics/Partitions/KPlancherel/RaisingOperatorDeterminant
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Partitions/KPlancherel/RaisingOperatorDeterminant
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Jacobi–Trudi determinants and cross-root Newton factorization. -/

module

public import OmegaBuild.Commands
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.MonoidAlgebra.Lift
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.FieldSimp

/-!
Jacobi–Trudi evaluation of the full triangular raising-operator expansion and
Newton factorization of cross roots at a rectangular block.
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

/-- The monic Newton polynomial of degree `a` for the ordered nodes `y`. -/
noncomputable def newtonRow (y : ℕ → R) (a : ℕ) : R[X] :=
  ∏ j ∈ range a, (X - C (y j))

private theorem newtonRow_succ (y : ℕ → R) (a : ℕ) :
    newtonRow y (a + 1) = (X - C (y 0)) * newtonRow (fun j => y (j + 1)) a := by
  unfold newtonRow
  rw [Nat.add_comm a 1, Finset.prod_range_add, Finset.prod_range_one]
  simp only [Nat.add_comm 1]

private theorem newtonRow_monic (y : ℕ → R) (a : ℕ) : (newtonRow y a).Monic :=
  monic_prod_of_monic _ _ fun j _ => monic_X_sub_C (y j)

private theorem newtonRow_natDegree [Nontrivial R] (y : ℕ → R) (a : ℕ) :
    (newtonRow y a).natDegree = a := by
  unfold newtonRow
  rw [natDegree_prod_of_monic _ _ (fun j _ => monic_X_sub_C (y j))]
  simp

private theorem sum_newtonRow_cons {n : ℕ} (y : ℕ → R) (c₀ : R) (c : Fin n → R) :
    (∑ j : Fin (n + 1), C ((Fin.cons c₀ c : Fin (n + 1) → R) j) * newtonRow y j.val) =
      C c₀ + (X - C (y 0)) * ∑ j : Fin n, C (c j) * newtonRow (fun b => y (b + 1)) j.val := by
  rw [Fin.sum_univ_succ, Finset.mul_sum]
  simp only [Fin.cons_zero, Fin.val_zero, newtonRow, prod_range_zero, mul_one, Fin.cons_succ]
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  change C (c j) * newtonRow y (j.val + 1) =
    (X - C (y 0)) * (C (c j) * newtonRow (fun b => y (b + 1)) j.val)
  rw [newtonRow_succ]
  ac_rfl

private theorem degree_div_linear_lt [Nontrivial R] {n : ℕ} (p : R[X]) (x : R)
    (h : p.degree < ((n + 1 : ℕ) : WithBot ℕ)) :
    (p /ₘ (X - C x)).degree < (n : WithBot ℕ) := by
  by_cases hp : p = 0
  · simp [hp]
  have h' := degree_divByMonic_lt p (X - C x) hp (by simp)
  rw [degree_eq_natDegree hp] at h h'
  cases hd : (p /ₘ (X - C x)).degree with
  | bot => exact WithBot.bot_lt_coe _
  | coe d =>
    rw [hd] at h'
    have hd' : d < p.natDegree := WithBot.coe_lt_coe.mp h'
    have hp' : p.natDegree < n + 1 := WithBot.coe_lt_coe.mp h
    exact WithBot.coe_lt_coe.mpr (show d < n by omega)

private theorem exists_newtonRow_coefficients [Nontrivial R]
    (n a : ℕ) (y : ℕ → R) (q : R[X])
    (h : q.degree < ((n - a : ℕ) : WithBot ℕ)) :
    ∃ c : Fin n → R,
      (∀ j : Fin n, j.val < a → c j = 0) ∧
      (∀ j : Fin n, j.val = a → c j = q.eval (y a)) ∧
      newtonRow y a * q = ∑ j : Fin n, C (c j) * newtonRow y j.val := by
  induction n generalizing a y q with
  | zero =>
    have hq : q = 0 := by
      by_contra hn
      rw [degree_eq_natDegree hn, Nat.zero_sub] at h
      exact (Nat.not_lt_zero _ (WithBot.coe_lt_coe.mp h))
    refine ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j, ?_⟩
    simp [hq]
  | succ n ih =>
    cases a with
    | zero =>
      let p := q /ₘ (X - C (y 0))
      have hp : p.degree < (n : WithBot ℕ) := degree_div_linear_lt q (y 0) (by simpa using h)
      obtain ⟨c, _, _, hc⟩ := ih 0 (fun j => y (j + 1)) p (by simpa using hp)
      have hp' : p = ∑ j : Fin n, C (c j) * newtonRow (fun b => y (b + 1)) j.val := by
        simpa [newtonRow] using hc
      refine ⟨Fin.cons (q.eval (y 0)) c, fun j hj => (Nat.not_lt_zero _ hj).elim, ?_, ?_⟩
      · intro j hj
        have he : j = 0 := Fin.ext hj
        simp [he]
      rw [sum_newtonRow_cons, ← hp']
      have hdiv := modByMonic_add_div q (X - C (y 0))
      rw [modByMonic_X_sub_C_eq_C_eval] at hdiv
      simpa only [newtonRow, prod_range_zero, one_mul, p] using hdiv.symm
    | succ a =>
      obtain ⟨c, hzero, hdiag, hc⟩ := ih a (fun j => y (j + 1)) q (by simpa using h)
      refine ⟨Fin.cons 0 c, ?_, ?_, ?_⟩
      · intro j
        refine Fin.cases (by simp) (fun j hj => ?_) j
        exact hzero j (Nat.lt_of_succ_lt_succ hj)
      · intro j
        refine Fin.cases (by simp) (fun j hj => ?_) j
        exact hdiag j (Nat.succ.inj hj)
      rw [sum_newtonRow_cons, newtonRow_succ, C_0, zero_add, ← hc, mul_assoc]

/-- For a common linear row map, multiplying each Newton row by a polynomial
of complementary degree multiplies the determinant by its value at that row's node. -/
theorem det_apply_newtonRows {n : ℕ} (y : ℕ → R) (q : Fin n → R[X])
    (h : ∀ a : Fin n, (q a).degree < ((n - a.val : ℕ) : WithBot ℕ))
    (φ : R[X] →ₗ[R] (Fin n → R)) :
    (Matrix.of fun a => φ (newtonRow y a.val * q a)).det =
      (∏ a : Fin n, (q a).eval (y a.val)) *
        (Matrix.of fun a : Fin n => φ (X ^ a.val)).det := by
  classical
  nontriviality R
  choose c hzero hdiag hsum using fun a : Fin n =>
    exists_newtonRow_coefficients n a.val y (q a) (h a)
  let A : Matrix (Fin n) (Fin n) R := Matrix.of c
  let B : Matrix (Fin n) (Fin n) R := Matrix.of fun a => φ (newtonRow y a.val)
  have hA : A.det = ∏ a : Fin n, (q a).eval (y a.val) := by
    rw [Matrix.det_of_isUpperTriangular (M := A) (fun a b hab => hzero a b hab)]
    exact Finset.prod_congr rfl fun a _ => hdiag a a rfl
  have hAB : (Matrix.of fun a => φ (newtonRow y a.val * q a)) = A * B := by
    ext a b
    simp only [Matrix.of_apply, Matrix.mul_apply, A, B, hsum a, map_sum, Finset.sum_apply,
      ← smul_eq_C_mul, map_smul, Pi.smul_apply, smul_eq_mul]
  let T : Matrix (Fin n) (Fin n) R := Matrix.of fun a b => (newtonRow y a.val).coeff b.val
  let V : Matrix (Fin n) (Fin n) R := Matrix.of fun a => φ (X ^ a.val)
  have hT : T.det = 1 := by
    have htri : T.IsLowerTriangular := by
      intro a b hab
      change (newtonRow y a.val).coeff b.val = 0
      apply coeff_eq_zero_of_natDegree_lt
      rw [newtonRow_natDegree]
      exact hab
    rw [Matrix.det_of_isLowerTriangular _ htri]
    apply Finset.prod_eq_one
    intro a _
    change (newtonRow y a.val).coeff a.val = 1
    simpa only [newtonRow_natDegree] using (newtonRow_monic y a.val).coeff_natDegree
  have hB : B = T * V := by
    ext a b
    have hexp : newtonRow y a.val =
        ∑ i : Fin n, C ((newtonRow y a.val).coeff i.val) * X ^ i.val := by
      rw [Fin.sum_univ_eq_sum_range
        (fun j => C ((newtonRow y a.val).coeff j) * X ^ j)]
      exact (newtonRow y a.val).as_sum_range_C_mul_X_pow'
        (by simpa only [newtonRow_natDegree] using a.isLt)
    rw [Matrix.mul_apply]
    change φ (newtonRow y a.val) b =
      ∑ i : Fin n, (newtonRow y a.val).coeff i.val * φ (X ^ i.val) b
    conv_lhs => rw [hexp]
    simp only [map_sum, Finset.sum_apply, ← smul_eq_C_mul, map_smul, Pi.smul_apply, smul_eq_mul]
  rw [hAB, Matrix.det_mul, hA, hB, Matrix.det_mul, hT, one_mul]

private noncomputable def shiftedRowMap {n : ℕ} (f : ℤ → R) (w : ℤ) :
    R[X] →ₗ[R] (Fin n → R) :=
  Polynomial.lsum fun d =>
    (LinearMap.id : R →ₗ[R] R).smulRight (fun b : Fin n => f (w + b.val - d))

private theorem shiftedRowMap_pow {n : ℕ} (f : ℤ → R) (w : ℤ) (d : ℕ) (b : Fin n) :
    shiftedRowMap f w (X ^ d) b = f (w + b.val - d) := by
  have hx : (X : R[X]) ^ d = monomial d 1 := by
    rw [← C_mul_X_pow_eq_monomial, C_1, one_mul]
  rw [hx]
  simp [shiftedRowMap, sum_monomial_index]

private noncomputable def incomingPolynomial {ι : Type*} (s : Finset ι) (x : ι → R) : R[X] :=
  ∏ u ∈ s, (1 - C (x u) * X)

private theorem incomingPolynomial_natDegree {ι : Type*} (s : Finset ι) (x : ι → R) :
    (incomingPolynomial s x).natDegree ≤ s.card := by
  unfold incomingPolynomial
  refine (natDegree_prod_le _ _).trans ?_
  calc
    ∑ u ∈ s, (1 - C (x u) * X).natDegree ≤ ∑ _ ∈ s, 1 := by
      refine Finset.sum_le_sum fun u _ => ?_
      refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
      simpa only [pow_one] using natDegree_C_mul_X_pow_le (x u) 1
    _ = s.card := by simp

/-- Row-local choices of incoming and outgoing cross roots for a rectangular block.
The exponent records the Jacobi–Trudi row after the shifts. A zero outgoing weight
omits the corresponding root. -/
private theorem shift_crossRows {ι : Type*} {n : ℕ}
    (s : Finset ι) (x : ι → R) (y : ℕ → R) (a : Fin n)
    (f : ℤ → R) (w : ℤ) (b : Fin n) :
    shiftedRowMap f w (newtonRow y a.val * incomingPolynomial s x) b =
      ∑ I ∈ s.powerset, ∑ O ∈ (range a.val).powerset,
        ((-1 : R) ^ (I.card + O.card) * (∏ u ∈ I, x u) * (∏ j ∈ O, y j)) *
          f (w + b.val - ((a.val : ℤ) + I.card - O.card)) := by
  classical
  unfold newtonRow incomingPolynomial
  rw [Finset.prod_sub (fun _ => (X : R[X])) (fun j => C (y j)),
    Finset.prod_sub (fun _ => (1 : R[X])) (fun u => C (x u) * X)]
  rw [mul_comm, Finset.sum_mul]
  simp_rw [Finset.mul_sum, map_sum, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro I _
  apply Finset.sum_congr rfl
  intro O hO
  have ho := Finset.card_le_card (Finset.mem_powerset.mp hO)
  rw [Finset.card_range] at ho
  simp only [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
    ← map_prod]
  have hp :
      (((-1 : R[X]) ^ I.card) * (C (∏ u ∈ I, x u) * X ^ I.card)) *
        (((-1 : R[X]) ^ O.card) * X ^ (range a.val \ O).card * C (∏ j ∈ O, y j)) =
      C (((-1 : R) ^ (I.card + O.card) * (∏ u ∈ I, x u) * (∏ j ∈ O, y j))) *
        X ^ (I.card + (a.val - O.card)) := by
    rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp hO), Finset.card_range,
      pow_add, map_mul, map_mul, map_mul, pow_add]
    simp only [map_pow, map_neg, map_one]
    ac_rfl
  rw [hp, ← smul_eq_C_mul, map_smul, Pi.smul_apply, smul_eq_mul, shiftedRowMap_pow]
  rw [Nat.cast_add, Nat.cast_sub ho]
  ring_nf

/-- Summing cross-root choices in each row of a rectangular Jacobi–Trudi block
factors its determinant. Incoming roots have weights `x`, outgoing roots have weights
`y`, and `s a` lists the incoming roots available at row `a`. -/
theorem det_crossRaisingRows {ι : Type*} {n : ℕ} (s : Fin n → Finset ι)
    (x : ι → R) (y : ℕ → R) (h : ∀ a, (s a).card < n - a.val)
    (f : ℤ → R) (w : ℤ) :
    (Matrix.of fun a b : Fin n =>
      ∑ I ∈ (s a).powerset, ∑ O ∈ (range a.val).powerset,
        ((-1 : R) ^ (I.card + O.card) * (∏ u ∈ I, x u) * (∏ j ∈ O, y j)) *
          f (w + b.val - ((a.val : ℤ) + I.card - O.card))).det =
      (∏ a : Fin n, ∏ u ∈ s a, (1 - x u * y a.val)) *
        (Matrix.of fun a b : Fin n => f (w + b.val - a.val)).det := by
  have hdeg (a : Fin n) :
      (incomingPolynomial (s a) x).degree < ((n - a.val : ℕ) : WithBot ℕ) :=
    degree_le_natDegree.trans_lt <|
      WithBot.coe_lt_coe.mpr ((incomingPolynomial_natDegree (s a) x).trans_lt (h a))
  have hleft :
      (Matrix.of fun a => shiftedRowMap f w (newtonRow y a.val * incomingPolynomial (s a) x)) =
        (Matrix.of fun a b : Fin n =>
          ∑ I ∈ (s a).powerset, ∑ O ∈ (range a.val).powerset,
            ((-1 : R) ^ (I.card + O.card) * (∏ u ∈ I, x u) * (∏ j ∈ O, y j)) *
              f (w + b.val - ((a.val : ℤ) + I.card - O.card))) := by
    ext a b
    exact shift_crossRows (s a) x y a f w b
  have hright :
      (Matrix.of fun a : Fin n => shiftedRowMap f w (X ^ a.val)) =
        (Matrix.of fun a b : Fin n => f (w + b.val - a.val)) := by
    ext a b
    exact shiftedRowMap_pow f w a.val b
  rw [← hleft, det_apply_newtonRows y (fun a => incomingPolynomial (s a) x) hdeg, hright]
  congr 1
  apply Finset.prod_congr rfl
  intro a _
  simp [incomingPolynomial, eval_prod]

private theorem det_sum_rows {n : ℕ} {κ : Fin n → Type*} (choices : ∀ a, Finset (κ a))
    (v : ∀ a, κ a → Fin n → R) :
    (Matrix.of fun a b => ∑ c ∈ choices a, v a c b).det =
      ∑ C ∈ Fintype.piFinset choices, (Matrix.of fun a b => v a (C a) b).det := by
  classical
  rw [← Matrix.det_transpose (Matrix.of _), Matrix.det_apply']
  have hC (C : ∀ a, κ a) :
      (Matrix.of fun a b => v a (C a) b).det =
        ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : R) * ∏ a, v a (C a) (σ a) := by
    rw [← Matrix.det_transpose (Matrix.of _), Matrix.det_apply']
    rfl
  simp only [hC, Matrix.transpose_apply, Matrix.of_apply]
  simp_rw [Finset.prod_univ_sum, Finset.mul_sum]
  exact Finset.sum_comm

/-- The sum over independent cross-root selections of the shifted Jacobi–Trudi
determinants, with each selection weighted by its sign and exterior shifts. -/
theorem sum_det_crossRaisingRows {ι : Type*} {n : ℕ} (s : Fin n → Finset ι)
    (x : ι → R) (y : ℕ → R) (h : ∀ a, (s a).card < n - a.val)
    (f : ℤ → R) (w : ℤ) :
    (∑ C ∈ Fintype.piFinset (fun a : Fin n => (s a).powerset ×ˢ (range a.val).powerset),
      (∏ a : Fin n, ((-1 : R) ^ ((C a).1.card + (C a).2.card) *
        (∏ u ∈ (C a).1, x u) * (∏ j ∈ (C a).2, y j))) *
      (Matrix.of fun a b : Fin n => f (w + b.val -
        ((a.val : ℤ) + (C a).1.card - (C a).2.card))).det) =
      (∏ a : Fin n, ∏ u ∈ s a, (1 - x u * y a.val)) *
        (Matrix.of fun a b : Fin n => f (w + b.val - a.val)).det := by
  let choices (a : Fin n) := (s a).powerset ×ˢ (range a.val).powerset
  let weight (c : Finset ι × Finset ℕ) : R :=
    ((-1 : R) ^ (c.1.card + c.2.card) * (∏ u ∈ c.1, x u) * (∏ j ∈ c.2, y j))
  let v (a : Fin n) (c : Finset ι × Finset ℕ) (b : Fin n) : R :=
    f (w + b.val - ((a.val : ℤ) + c.1.card - c.2.card))
  let M : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun a b => ∑ c ∈ choices a, weight c * v a c b
  have hm : M.det = _ :=
    (det_sum_rows choices (fun a c b => weight c * v a c b)).trans <| by
      apply Finset.sum_congr rfl
      intro C _
      exact Matrix.det_mul_column (fun a => weight (C a)) (Matrix.of fun a b => v a (C a) b)
  rw [← hm]
  have hm' : M = Matrix.of (fun a b : Fin n =>
      ∑ I ∈ (s a).powerset, ∑ O ∈ (range a.val).powerset,
        ((-1 : R) ^ (I.card + O.card) * (∏ u ∈ I, x u) * (∏ j ∈ O, y j)) *
          f (w + b.val - ((a.val : ℤ) + I.card - O.card))) := by
    ext a b
    change (∑ c ∈ choices a, weight c * v a c b) =
      ∑ I ∈ (s a).powerset, ∑ O ∈ (range a.val).powerset, weight (I, O) * v a (I, O) b
    simp only [choices, Finset.sum_product]
  rw [hm']
  exact det_crossRaisingRows s x y h f w

end Omega.RaisingOperatorDeterminant
