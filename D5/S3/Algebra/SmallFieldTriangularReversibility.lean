/- GID: D5/S3/Algebra/SmallFieldTriangularReversibility
   generality: I
   mirror-B: D5/B/S3/Algebra/SmallFieldTriangularReversibility
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [lit/nhan2026infinitelowertriangular]
   utility: none
   digest: Triangular reversal over the two smallest fields. -/

module

public import D5.S3.Algebra.LaurentScalarRigidity
public import D5.S3.Algebra.LaurentBlockBasis
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FinCases

/-! Polynomial obstructions for lower triangular reversers over the two smallest fields. -/

compile_only_with_mathlib

public section

noncomputable section

namespace SmallFieldTriangularReversibility

open Polynomial LaurentBlockBasis
open LaurentPolynomial (T T_add T_pow)
open scoped LaurentPolynomial

private def normForm {R : Type*} [CommRing R] (q a b : R) : R :=
  a ^ 2 + q * a * b + b ^ 2

private theorem polynomial_norm {F : Type*} [Field F] (q : F[X])
    (hq : 1 < q.natDegree) (u : F) (hu : u ≠ 0) :
    ¬ ∃ a b : F[X], normForm q a b = C u * X := by
  classical
  intro hex
  let P (d : ℕ) : Prop := ∃ a b : F[X], b.natDegree = d ∧ normForm q a b = C u * X
  have hex' : ∃ d, P d := by
    obtain ⟨a, b, hab⟩ := hex
    exact ⟨b.natDegree, a, b, rfl, hab⟩
  obtain ⟨a, b, hdeg, hab⟩ := Nat.find_spec hex'
  have hmin (v w : F[X]) (h : normForm q v w = C u * X) :
      b.natDegree ≤ w.natDegree :=
    hdeg ▸ Nat.find_min' hex' ⟨v, w, rfl, h⟩
  have hright : normForm q (-b) (a + q * b) = C u * X := by
    calc
      _ = normForm q a b := by unfold normForm; ring
      _ = _ := hab
  have hleft : normForm q (b + q * a) (-a) = C u * X := by
    calc
      _ = normForm q a b := by unfold normForm; ring
      _ = _ := hab
  have hne (v w : F[X]) (h : normForm q v w = C u * X) : w ≠ 0 := by
    rintro rfl
    have h' : v ^ 2 = C u * X := by simpa [normForm] using h
    have hdeg' := congrArg Polynomial.natDegree h'
    rw [natDegree_pow] at hdeg'
    have hc : (C u * (X : F[X])).natDegree = 1 := by
      simpa using natDegree_C_mul_X_pow 1 u hu
    rw [hc] at hdeg'
    omega
  have hb := hne a b hab
  have hL := hne (b + q * a) (-a) hleft
  have hR := hne (-b) (a + q * b) hright
  have hLmin := hmin (b + q * a) (-a) hleft
  have hRmin := hmin (-b) (a + q * b) hright
  have hsum : (-a) + (a + q * b) = q * b := by ring
  have hmax := natDegree_add_le (-a) (a + q * b)
  rw [hsum, natDegree_mul (by intro h; simp [h] at hq) hb] at hmax
  have hprod : 2 * b.natDegree + q.natDegree ≤ ((-a) * (a + q * b)).natDegree := by
    rw [natDegree_mul hL hR]
    rw [le_max_iff] at hmax
    omega
  have hdiff : (-a) * (a + q * b) = b ^ 2 - C u * X := by
    calc
      _ = b ^ 2 - normForm q a b := by unfold normForm; ring
      _ = _ := by rw [hab]
  have hcap := natDegree_sub_le (b ^ 2) (C u * (X : F[X]))
  have hc : (C u * (X : F[X])).natDegree ≤ 1 := by
    simpa using natDegree_C_mul_X_pow_le u 1
  rw [← hdiff, natDegree_pow] at hcap
  omega

private theorem no_laurent_norm_X {F : Type*} [Field F]
    (w : F[X]) (hw : w.natDegree = 3) (hw₀ : w.coeff 0 ≠ 0)
    (u : F) (hu : u ≠ 0) (a b : LaurentPolynomial F) :
    normForm ((2 + X * w : F[X]).toLaurent) a b ≠ LaurentPolynomial.C u * T 1 := by
  classical
  intro h
  let q : F[X] := 2 + X * w
  let P (n : ℕ) : Prop := ∃ A B : F[X], A.toLaurent = a * T n ∧ B.toLaurent = b * T n
  obtain ⟨i, A, hA⟩ := LaurentPolynomial.exists_T_pow a
  obtain ⟨j, B, hB⟩ := LaurentPolynomial.exists_T_pow b
  have hex : ∃ n, P n := by
    use i + j, A * X ^ j, B * X ^ i
    simp only [map_mul, toLaurent_X_pow, hA, hB, mul_assoc, ← T_add, Nat.cast_add]
    rw [add_comm (j : ℤ) i]
    simp
  let n := Nat.find hex
  obtain ⟨A, B, hnA, hnB⟩ := Nat.find_spec hex
  change A.toLaurent = a * T n at hnA
  change B.toLaurent = b * T n at hnB
  have hscaled : normForm q A B = C u * X ^ (2 * n + 1) := by
    apply Polynomial.toLaurent_injective
    simp only [normForm, map_add, map_mul, map_pow, toLaurent_C, hnA, hnB]
    calc
      _ = normForm q.toLaurent a b * (T (n : ℤ) : LaurentPolynomial F) ^ 2 := by
        unfold normForm
        ring
      _ = _ := by
        change normForm q.toLaurent a b = _ at h
        rw [h, mul_assoc, T_pow, ← T_add]
        have he : ((↑(2 * n + 1) : ℤ)) = 1 + 2 * (n : ℤ) := by
          push_cast
          omega
        simp only [toLaurent_X, T_pow, mul_one, Nat.cast_ofNat, he]
  have hn : n = 0 := by
    by_contra hzero
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    have hsplit : (A + B)^2 + X * w * ((A + B) * B - B^2) =
        C u * X ^ (2 * n + 1) := by
      calc
        _ = normForm q A B := by unfold normForm q; ring
        _ = _ := hscaled
    have hconst : (A + B).coeff 0 = 0 := by
      have h' := congrArg (fun p : F[X] => p.coeff 0) hsplit
      have hpow : ((X : F[X]) ^ (2 * n + 1)).coeff 0 = 0 := by
        have hn' : 0 ≠ 2 * n + 1 := by omega
        rw [coeff_X_pow, ite_eq_right (by exact hn')]
      have h'': (A + B).coeff 0 * (A + B).coeff 0 = 0 := by
        simpa only [coeff_add, mul_coeff_zero, coeff_X_zero, zero_mul, add_zero,
          pow_two, hpow, mul_zero] using h'
      exact (mul_eq_zero.mp h'').elim id id
    obtain ⟨D, hD⟩ := X_dvd_iff.mpr hconst
    have heq : X * (X * D ^ 2 + w * ((X * D) * B - B ^ 2)) = C u * X ^ (2 * n + 1) := by
      rw [← hsplit, hD]
      ring
    have hB₀ : B.coeff 0 = 0 := by
      have h' := congrArg (fun p : F[X] => p.coeff 1) heq
      have hpow : ((X : F[X]) ^ (2 * n + 1)).coeff 1 = 0 := by
        have hn' : 1 ≠ 2 * n + 1 := by omega
        rw [coeff_X_pow, ite_eq_right (by exact hn')]
      simp only [coeff_X_mul, mul_coeff_zero, coeff_add, coeff_sub, coeff_X_zero,
        zero_mul, zero_add, zero_sub, pow_two, coeff_C_mul, hpow, mul_zero] at h'
      exact (mul_eq_zero.mp (neg_eq_zero.mp ((mul_eq_zero.mp h').resolve_left hw₀))).elim id id
    have hA₀ : A.coeff 0 = 0 := by simpa [coeff_add, hB₀] using hconst
    obtain ⟨A', hA'⟩ := X_dvd_iff.mpr hA₀
    obtain ⟨B', hB'⟩ := X_dvd_iff.mpr hB₀
    have hshort (U U' : F[X]) (s : LaurentPolynomial F) (hU : U = X * U')
        (hU' : U.toLaurent = s * T n) : U'.toLaurent = s * T k := by
      have he : (T 1 : LaurentPolynomial F) * U'.toLaurent =
          (T 1 : LaurentPolynomial F) * (s * T k) := by
        rw [← toLaurent_X, ← map_mul, ← hU, hU', hk]
        rw [show (↑k.succ : ℤ) = 1 + k by omega, T_add, toLaurent_X]
        ring
      exact (LaurentPolynomial.isUnit_T 1).mul_right_inj.mp he
    have hcontra : n ≤ k := Nat.find_min' hex
      ⟨A', B', hshort _ _ _ hA' hnA, hshort _ _ _ hB' hnB⟩
    omega
  have hq : 1 < q.natDegree := by
    have hd : ((X : F[X]) * w).natDegree = 4 := by
      rw [natDegree_mul X_ne_zero (by intro h; simp [h] at hw), natDegree_X, hw]
    dsimp [q]
    rw [natDegree_add_eq_right_of_natDegree_lt (by rw [hd]; simp), hd]
    decide
  apply polynomial_norm q hq u hu
  exact ⟨A, B, by simpa [hn] using hscaled⟩

private theorem cubic_coefficients {F : Type*} [Field F] (a b c : F) :
    let w : F[X] := X ^ 3 + C c * X ^ 2 + C b * X + C a
    w.Monic ∧ w.natDegree = 3 := by
  let w : F[X] := X ^ 3 + C c * X ^ 2 + C b * X + C a
  change w.Monic ∧ w.natDegree = 3
  have htop : w.coeff 3 = 1 := by simp [w, coeff_add, coeff_X_pow, coeff_C_mul]
  have hle : w.natDegree ≤ 3 := by
    dsimp [w]
    refine (natDegree_add_le _ _).trans (max_le ?_ (by simp))
    refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
    · refine (natDegree_add_le _ _).trans (max_le (by simp) ?_)
      exact (natDegree_C_mul_X_pow_le c 2).trans (by decide)
    · simpa only [pow_one] using (natDegree_C_mul_X_pow_le b 1).trans (by decide : 1 ≤ 3)
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one 3 hle htop,
    hle.antisymm (le_natDegree_of_ne_zero (by rw [htop]; exact one_ne_zero))⟩

section Matrices

variable {F : Type*} [Field F]

local notation "L" => LaurentPolynomial F
local notation "Mat" => Matrix (Fin 2) (Fin 2) L
local notation "x" => (T 1 : L)
local notation "xinv" => (T (-1) : L)

private def topLeft (u : L) : L := 1 + (2 * u - 1) * x + u ^ 2 * x ^ 2
private def offDiag (u : L) : L := u - 1 + u ^ 2 * x
private def bottomRight (u : L) : L := 1 - u ^ 2 * x

private def forward (u : L) : Mat :=
  !![topLeft u, -x * offDiag u; offDiag u, bottomRight u]

private def backward (u : L) : Mat :=
  !![bottomRight u, x * offDiag u; -offDiag u, topLeft u]

private def conjugator : Mat := !![0, x; 1, 0]
private def conjugatorInv : Mat := !![0, 1; xinv, 0]

private theorem x_mul_xinv : x * xinv = 1 := by
  rw [← T_add]
  exact LaurentPolynomial.T_zero

private theorem det_forward (u : L) : (forward u).det = 1 := by
  simp only [forward, Matrix.det_fin_two_of, topLeft, bottomRight, offDiag]
  ring

private theorem inverse_forward (u : L) :
    forward u * backward u = 1 ∧ backward u * forward u = 1 := by
  have hp : (T 2 : L) = x ^ 2 := (T_pow 1 2).symm
  constructor <;> (apply Matrix.ext; intro i j; fin_cases i <;> fin_cases j) <;>
    simp [forward, backward, Matrix.mul_apply, Fin.sum_univ_two, topLeft, bottomRight, offDiag]
  all_goals
    try simp only [hp]
    ring

private theorem inverse_conjugator :
    conjugator * conjugatorInv = (1 : Mat) ∧ conjugatorInv * conjugator = (1 : Mat) := by
  have hi : xinv * x = 1 := (mul_comm _ _).trans x_mul_xinv
  constructor <;> simp only [conjugator, conjugatorInv, Matrix.mul_fin_two,
    Matrix.one_fin_two, x_mul_xinv, hi, mul_zero, zero_mul, zero_add, add_zero, mul_one]

private theorem reverses_forward (u : L) :
    conjugator * forward u = backward u * conjugator := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [conjugator, forward, backward, Matrix.mul_apply, Fin.sum_univ_two]

private theorem trace_forward (u : L) :
    forward u + backward u = (topLeft u + bottomRight u) • (1 : Mat) := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [forward, backward, add_comm]

private theorem determinant_centralizer [IsDomain L] (u : L)
    (hc : IsCoprime (offDiag u) (bottomRight u - topLeft u)) (hr : offDiag u ≠ 0)
    {M : Mat} (hM : M * forward u = forward u * M) :
    ∃ a b : L, M.det = normForm (topLeft u + bottomRight u) a b := by
  have e₀ : M 0 0 * topLeft u + M 0 1 * offDiag u =
      topLeft u * M 0 0 + (-x * offDiag u) * M 1 0 := by
    simpa [forward, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun N : Mat => N 0 0) hM
  have e₁ : M 1 0 * topLeft u + M 1 1 * offDiag u =
      offDiag u * M 0 0 + bottomRight u * M 1 0 := by
    simpa [forward, Matrix.mul_apply, Fin.sum_univ_two] using congrArg (fun N : Mat => N 1 0) hM
  have h₀ : M 0 1 = -x * M 1 0 := by
    apply mul_right_cancel₀ hr
    linear_combination e₀
  have h₁ : offDiag u * (M 1 1 - M 0 0) = (bottomRight u - topLeft u) * M 1 0 := by
    linear_combination e₁
  have hdiv : offDiag u ∣ M 1 0 :=
    hc.dvd_of_dvd_mul_left ⟨M 1 1 - M 0 0, h₁.symm⟩
  obtain ⟨b, hb⟩ := hdiv
  have hdiag : M 1 1 = M 0 0 + b * (bottomRight u - topLeft u) := by
    apply mul_left_cancel₀ hr
    rw [hb] at h₁
    linear_combination h₁
  let a := M 0 0 - b * topLeft u
  refine ⟨a, b, ?_⟩
  rw [Matrix.det_fin_two, h₀, hdiag, hb]
  have hdet : topLeft u * bottomRight u + x * offDiag u ^ 2 = 1 := by
    have ht := det_forward u
    simp only [forward, Matrix.det_fin_two_of] at ht
    linear_combination ht
  unfold a normForm
  linear_combination b ^ 2 * hdet

private theorem matrix_obstruction (u : L) (w : F[X]) (hw : w.natDegree = 3)
    (hw₀ : w.coeff 0 ≠ 0) (htr : topLeft u + bottomRight u = (2 + X * w).toLaurent)
    (hc : IsCoprime (offDiag u) (bottomRight u - topLeft u)) (hr : offDiag u ≠ 0)
    {S : Mat} (hS : S * forward u = backward u * S) (hSq : S * S = 1) : False := by
  have : IsDomain L := IsLocalization.Away.isDomain L (X_ne_zero (R := F))
  have hJ := reverses_forward u
  obtain ⟨hJJ', hJ'J⟩ := inverse_conjugator (F := F)
  obtain ⟨hAB, hBA⟩ := inverse_forward u
  have hJ'A : conjugatorInv * forward u = backward u * conjugatorInv := by
    calc
      _ = conjugatorInv * forward u * (conjugator * conjugatorInv) := by rw [hJJ', mul_one]
      _ = conjugatorInv * forward u * conjugator * conjugatorInv := by simp only [mul_assoc]
      _ = _ := by
        have hAJ : forward u * conjugator = conjugator * backward u := by
          calc
            _ = forward u * (conjugator * forward u) * backward u := by
              rw [mul_assoc (forward u) (conjugator * forward u), mul_assoc conjugator,
                hAB, mul_one]
            _ = _ := by rw [hJ, ← mul_assoc (forward u), hAB, one_mul]
        rw [mul_assoc conjugatorInv (forward u), hAJ, ← mul_assoc conjugatorInv, hJ'J, one_mul]
  have hSB : S * backward u = forward u * S := by
    calc
      _ = (forward u * backward u) * S * backward u := by rw [hAB, one_mul]
      _ = forward u * (backward u * S) * backward u := by simp only [mul_assoc]
      _ = _ := by rw [← hS]; simp [mul_assoc, hAB]
  have hcomm : (S * conjugatorInv) * forward u = forward u * (S * conjugatorInv) := by
    rw [mul_assoc, hJ'A, ← mul_assoc, hSB, mul_assoc]
  obtain ⟨a, b, hdet⟩ := determinant_centralizer u hc hr hcomm
  have hδ : S.det * S.det = 1 := by
    simpa only [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hSq
  have hδ' : S.det = 1 ∨ S.det = -1 := by
    have h : (S.det - 1) * (S.det + 1) = 0 := by linear_combination hδ
    exact (mul_eq_zero.mp h).imp sub_eq_zero.mp (eq_neg_of_add_eq_zero_left)
  rw [Matrix.det_mul, conjugatorInv, Matrix.det_fin_two_of, zero_mul,
    one_mul, zero_sub, htr] at hdet
  have hn : normForm ((2 + X * w).toLaurent) (a * x) (b * x) =
      S.det * (-x) := by
    calc
      _ = normForm ((2 + X * w).toLaurent) a b * x ^ 2 := by unfold normForm; ring
      _ = _ := by
        rw [← hdet]
        linear_combination -S.det * x * (x_mul_xinv (F := F))
  rcases hδ' with hδ' | hδ'
  · apply no_laurent_norm_X w hw hw₀ (-1) (neg_ne_zero.mpr one_ne_zero) (a * x) (b * x)
    rw [hδ', one_mul] at hn
    simpa only [map_neg, map_one, neg_one_mul] using hn
  · apply no_laurent_norm_X w hw hw₀ 1 one_ne_zero (a * x) (b * x)
    rw [hδ', neg_mul_neg, one_mul] at hn
    simpa only [map_one, one_mul] using hn

private theorem commutes_with_all_scalars {ι : Type*} (S : (ι → L) →ₗ[F] (ι → L))
    (hx : ∀ v, S (x • v) = x • S v) : ∀ (r : L) v, S (r • v) = r • S v := by
  have hi : xinv * x = 1 := (mul_comm _ _).trans x_mul_xinv
  have hxi (v : ι → L) : S (xinv • v) = xinv • S v := by
    calc
      _ = xinv • (x • S (xinv • v)) := by rw [← mul_smul, hi, one_smul]
      _ = _ := by rw [← hx, ← mul_smul, x_mul_xinv, one_smul]
  have hT (n : ℤ) : ∀ v : ι → L, S ((T n : L) • v) = (T n : L) • S v := by
    refine n.inductionOn' 0 ?_ ?_ ?_
    · simp only [LaurentPolynomial.T_zero, one_smul, implies_true]
    · intro n _ hn v
      rw [T_add, mul_smul, hn, hx, ← mul_smul]
    · intro n _ hn v
      rw [sub_eq_add_neg, T_add, mul_smul, hn, hxi, ← mul_smul]
  intro r v
  induction r using LaurentPolynomial.induction_on' with
  | add p q hp hq => simp only [add_smul, map_add, hp, hq]
  | C_mul_T n a =>
    simp only [mul_smul, LaurentPolynomial.C_eq_algebraMap, algebraMap_smul, map_smul, hT]

private theorem ambient_obstruction (u : L) (a b c : F)
    (hw : Irreducible (X ^ 3 + C c * X ^ 2 + C b * X + C a)) (ha : a ≠ 0)
    (htr : topLeft u + bottomRight u = (2 + X * (X ^ 3 + C c * X ^ 2 + C b * X + C a)).toLaurent)
    (hc : IsCoprime (offDiag u) (bottomRight u - topLeft u)) (hr : offDiag u ≠ 0)
    (S : (Fin 2 → L) →ₗ[F] (Fin 2 → L))
    (hS : ∀ v, S (Matrix.toLinAlgEquiv' (forward u) v) =
      Matrix.toLinAlgEquiv' (backward u) (S v))
    (hSS : ∀ v, S (S v) = v) : False := by
  let w : F[X] := X ^ 3 + C c * X ^ 2 + C b * X + C a
  let Q : L := T 4 + LaurentPolynomial.C c * T 3 + LaurentPolynomial.C b * T 2 +
    LaurentPolynomial.C a * T 1
  let E : Mat ≃ₐ[L] Module.End L (Fin 2 → L) := Matrix.toLinAlgEquiv'
  have hAB : E (forward u) * E (backward u) = 1 := by
    rw [← map_mul E, (inverse_forward u).1, map_one E]
  have hB (v : Fin 2 → L) : S (E (backward u) v) = E (forward u) (S v) := by
    have h := hS (E (backward u) v)
    change S (E (forward u) (E (backward u) v)) = _ at h
    have h₁ : E (forward u) (E (backward u) v) = v :=
      congrArg (fun f : Module.End L _ => f v) hAB
    have h₂ : E (forward u) (E (backward u) (S (E (backward u) v))) =
        S (E (backward u) v) := congrArg (fun f : Module.End L _ => f (S (E (backward u) v))) hAB
    rw [h₁] at h
    rw [h, h₂]
  have hsum (v : Fin 2 → L) :
      E (forward u) v + E (backward u) v = (((2 : F) • (1 : L)) + Q) • v := by
    change (E (forward u) + E (backward u)) v = _
    rw [← map_add E, trace_forward, map_smul E, map_one E, LinearMap.smul_apply,
      Module.End.one_apply, htr]
    congr 1
    simp only [Q, map_add, map_mul, map_pow, map_ofNat, toLaurent_X,
      toLaurent_C, Algebra.smul_def, mul_one]
    have hxpow (k : ℕ) : x ^ k = (T (k : ℤ) : L) := by rw [T_pow]; simp
    have h2 : (T 2 : L) = x ^ 2 := (hxpow 2).symm
    have h3 : (T 3 : L) = x ^ 3 := (hxpow 3).symm
    have h4 : (T 4 : L) = x ^ 4 := (hxpow 4).symm
    norm_num only [h2, h3, h4, map_ofNat]
    ring
  have hQ (v : Fin 2 → L) : S (Q • v) = Q • S v := by
    have hs := calc
      S ((((2 : F) • (1 : L)) + Q) • v) =
          S (E (forward u) v + E (backward u) v) := by rw [hsum]
      _ = E (backward u) (S v) + E (forward u) (S v) := by rw [S.map_add, hS, hB]
      _ = (((2 : F) • (1 : L)) + Q) • S v := by rw [add_comm, hsum]
    simp only [add_smul, smul_assoc, one_smul, map_add, map_smul, add_left_cancel_iff] at hs
    exact hs
  have hx := LaurentScalarRigidity.map_T_one_smul F S a b c hw hQ
  let S' : Module.End L (Fin 2 → L) :=
    { toFun := S, map_add' := S.map_add, map_smul' := commutes_with_all_scalars S hx }
  let M := E.symm S'
  have hm : E M = S' := E.apply_symm_apply S'
  have hM : M * forward u = backward u * M := by
    apply E.injective
    simp only [map_mul, hm]
    exact LinearMap.ext hS
  have hmSq : M * M = 1 := by
    apply E.injective
    simp only [map_mul, map_one, hm]
    exact LinearMap.ext hSS
  have hw₀ : w.coeff 0 ≠ 0 := by
    have hv : w.coeff 0 = a := by simp [w]
    simpa only [hv] using ha
  have hdeg : w.natDegree = 3 := (cubic_coefficients a b c).2
  exact matrix_obstruction u w hdeg hw₀ htr hc hr hM hmSq

end Matrices

/-- A six-periodic lower unitriangular automorphism with a six-periodic lower triangular
reverser and no two-involution factorization in the full group. -/
def SixPeriodicReversal (F : Type*) [Semiring F] : Prop :=
  let V := ℕ →₀ F
  let entry (M : V ≃ₗ[F] V) (i j : ℕ) := M (Finsupp.single j 1) i
  ∃ A P : V ≃ₗ[F] V,
    (∀ i j, i < j → entry A i j = 0 ∧ entry P i j = 0) ∧
    (∀ i, entry A i i = 1) ∧
    (∀ i j, entry A (i+6) (j+6) = entry A i j ∧ entry P (i+6) (j+6) = entry P i j) ∧
    P * A * P⁻¹ = A⁻¹ ∧
    (∀ B C : V ≃ₗ[F] V, B * B = 1 → C * C = 1 → B * C ≠ A)

section Construction

variable {F : Type*} [Field F]
local notation "L" => LaurentPolynomial F
local notation "V" => (Fin 2 → L)
local notation "Mat" => Matrix (Fin 2) (Fin 2) L
local notation "x" => (T 1 : L)

private theorem conjugatorPower (k : ℕ) :
    (conjugator : Mat) ^ (2*k+1) = x ^ k • conjugator := by
  have hJ2 : (conjugator : Mat)^2 = x • (1 : Mat) := by
    rw [pow_two]
    simp only [conjugator, Matrix.mul_fin_two, zero_mul, mul_zero, zero_add, add_zero,
      mul_one, one_mul, Matrix.one_fin_two]
    ext i j : 1
    fin_cases i <;> fin_cases j <;> simp
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 2*(k+1)+1 = 2+(2*k+1) by omega, pow_add, hJ2, ih,
      smul_mul_assoc, one_mul, ← mul_smul, pow_succ']

private def matrixEquiv (M N : Mat) (h : M * N = 1) (h' : N * M = 1) : V ≃ₗ[L] V :=
  Matrix.toLin'OfInv h' h

private theorem construct (a b c d : F) (k : ℕ)
    (hw : Irreducible (X ^ 3 + C c * X ^ 2 + C b * X + C a)) (ha : a ≠ 0)
    (hm : (X ^ 3 + C c * X ^ 2 + C b * X + C a).Monic)
    (hd : (X ^ 3 + C c * X ^ 2 + C b * X + C a).natDegree = 3)
    (htr : topLeft (x + LaurentPolynomial.C d) + bottomRight (x + LaurentPolynomial.C d) =
      (2 + X * (X ^ 3 + C c * X ^ 2 + C b * X + C a)).toLaurent)
    (hc : IsCoprime (offDiag (x + LaurentPolynomial.C d))
      (bottomRight (x + LaurentPolynomial.C d) - topLeft (x + LaurentPolynomial.C d)))
    (hr : offDiag (x + LaurentPolynomial.C d) ≠ 0)
    (Ablock Pblock : Fin 6 → Fin 6 → F)
    (hl : ∀ i j, i < j → Ablock i j = 0 ∧ Pblock i j = 0)
    (hdiag : ∀ i, Ablock i i = 1)
    (hA : ∀ j : Fin 6, ∃ v : V, (forward (x + LaurentPolynomial.C d)).toLin' (blockVector d j) =
      (∑ i : Fin 6, Ablock i j • blockVector d i) +
        (X ^ 3 + C c * X ^ 2 + C b * X + C a).toLaurent • v)
    (hP : ∀ j : Fin 6, ∃ v : V, (x ^ k • (conjugator : Mat)).toLin' (blockVector d j) =
      (∑ i : Fin 6, Pblock i j • blockVector d i) +
        (X ^ 3 + C c * X ^ 2 + C b * X + C a).toLaurent • v) :
    SixPeriodicReversal F := by
  let u := x + LaurentPolynomial.C d
  let w : F[X] := X ^ 3 + C c * X ^ 2 + C b * X + C a
  have h0 : w.coeff 0 ≠ 0 := by simpa [w] using ha
  obtain ⟨B, _, transport⟩ := exists_ordered_basis w hm hd h0 d
  let A0 := matrixEquiv (forward u) (backward u) (inverse_forward u).1 (inverse_forward u).2
  let J := matrixEquiv conjugator conjugatorInv
    (inverse_conjugator (F := F)).1 (inverse_conjugator (F := F)).2
  let P0 := J ^ (2*k+1)
  have hP0 (v : V) : P0 v = (x ^ k • (conjugator : Mat)).toLin' v := by
    let Jmap := LinearEquiv.automorphismGroup.toLinearMapMonoidHom
      (R := L) (M := V)
    have hp : Jmap P0 = Matrix.toLinAlgEquiv' ((conjugator : Mat) ^ (2 * k + 1)) := by
      change Jmap (J ^ (2 * k + 1)) = _
      rw [map_pow, map_pow]
      rfl
    rw [conjugatorPower] at hp
    exact LinearMap.congr_fun hp v
  have pr (v : V) : P0 (A0 v) = A0.symm (P0 v) := by
    have h : (x ^ k • (conjugator : Mat)) * forward u =
        backward u * (x ^ k • (conjugator : Mat)) := by
      rw [smul_mul_assoc, mul_smul_comm, reverses_forward]
    rw [hP0, hP0]
    change (x ^ k • (conjugator : Mat)).toLin' ((forward u).toLin' v) =
      (backward u).toLin' ((x ^ k • (conjugator : Mat)).toLin' v)
    rw [← Matrix.toLin'_mul_apply, ← Matrix.toLin'_mul_apply, h]
  obtain ⟨al, ap, ad⟩ := transport (forward u).toLin'
    Ablock (fun _ _ h => (hl _ _ h).1) hA
  obtain ⟨pl, pp, _⟩ := transport (x ^ k • (conjugator : Mat)).toLin'
    Pblock (fun _ _ h => (hl _ _ h).2) hP
  let A := (B.repr.symm.trans (A0.restrictScalars F)).trans B.repr
  let P := (B.repr.symm.trans (P0.restrictScalars F)).trans B.repr
  refine ⟨A, P, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    simp only [A, P, LinearEquiv.trans_apply, Module.Basis.repr_symm_single,
      one_smul, LinearEquiv.restrictScalars_apply, hP0]
    exact ⟨al i j hij, pl i j hij⟩
  · intro i
    obtain ⟨⟨k', r⟩, hk⟩ := (Nat.divModEquiv 6).symm.surjective i
    have hei : k' * 6 + r.val = i := hk
    have diag := (ad r k').trans (hdiag r)
    rw [hei] at diag
    change B.repr (A0 (B.repr.symm (Finsupp.single i 1))) i = 1
    rw [B.repr_symm_single_one]
    exact diag
  · intro i j
    simp only [A, P, LinearEquiv.trans_apply, Module.Basis.repr_symm_single,
      one_smul, LinearEquiv.restrictScalars_apply, hP0]
    exact ⟨ap i j, pp i j⟩
  · apply (mul_inv_eq_iff_eq_mul).mpr
    apply LinearEquiv.ext
    intro v
    simpa [A, P, LinearEquiv.mul_apply] using congrArg B.repr (pr (B.repr.symm v))
  · intro S T hS hT hST
    have hrev : S * A = A⁻¹ * S := by
      have hiS : S⁻¹ = S := inv_eq_of_mul_eq_one_right hS
      have hiT : T⁻¹ = T := inv_eq_of_mul_eq_one_right hT
      rw [← hST, mul_inv_rev, hiS, hiT, ← mul_assoc, hS, one_mul, mul_assoc, hS, mul_one]
    let S0 := (B.repr.trans S).trans B.repr.symm
    apply ambient_obstruction u a b c hw ha htr hc hr S0.toLinearMap
    · intro v
      have h := congrArg (fun e : (ℕ →₀ F) ≃ₗ[F] (ℕ →₀ F) => e (B.repr v)) hrev
      change S (A (B.repr v)) = A.symm (S (B.repr v)) at h
      have hs : (A0.restrictScalars F).symm = A0.symm.restrictScalars F := rfl
      have eqv : S0 (A0 v) = A0.symm (S0 v) := by
        simpa only [A, S0, LinearEquiv.mul_apply, LinearEquiv.trans_apply,
          LinearEquiv.restrictScalars_apply, LinearEquiv.symm_trans_apply, hs,
          LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]
          using congrArg B.repr.symm h
      exact eqv
    · intro v
      have h := congrArg (fun e : (ℕ →₀ F) ≃ₗ[F] (ℕ →₀ F) => e (B.repr v)) hS
      simpa [S0, LinearEquiv.mul_apply] using congrArg B.repr.symm h

end Construction

local notation "L2" => LaurentPolynomial (ZMod 2)
local notation "L3" => LaurentPolynomial (ZMod 3)

private theorem char_laurent (p : ℕ) [Fact p.Prime] :
    (p : LaurentPolynomial (ZMod p)) = 0 := by
  simpa only [map_natCast, map_zero] using
    congrArg (LaurentPolynomial.C : ZMod p →+* LaurentPolynomial (ZMod p))
      (CharP.cast_eq_zero (ZMod p) p)

private def w2 : (ZMod 2)[X] := X ^ 3 + C 1 * X ^ 2 + C 0 * X + C 1

private def tableA2 : Fin 6 → Fin 6 → ZMod 2 :=
  ![![1, 0, 0, 1, 0, 1],
    ![0, 1, 0, 1, 1, 1],
    ![0, 0, 1, 1, 1, 0],
    ![0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 1]]

private def quotientA2 (x : L2) : Fin 6 → Fin 2 → L2 :=
  ![![1 + x, 1],
    ![1 + x, 1],
    ![1 + x + x ^ 2, 1 + x],
    ![x, 1],
    ![x + x ^ 3, x ^ 2],
    ![x ^ 2, x]]

set_option maxHeartbeats 1200000 in
-- The six column identities are each checked in their two Laurent coordinates.
private theorem blockA2 (j : Fin 6) :
    ∃ v : Fin 2 → L2, (forward ((T 1 : L2) + LaurentPolynomial.C (0 : ZMod 2))).toLin' (blockVector (F := ZMod 2) 0 j) =
      (∑ i : Fin 6, tableA2 j i • blockVector (F := ZMod 2) 0 i) + w2.toLaurent • v := by
  refine ⟨quotientA2 (T 1) j, ?_⟩
  funext i
  have hchar : (2 : L2) = 0 := by simpa only [Nat.cast_ofNat] using char_laurent 2
  simp only [forward, topLeft, offDiag, bottomRight, blockVector, w2, map_add, map_mul, map_pow,
    toLaurent_X, toLaurent_C]
  generalize (T 1 : L2) = t
  fin_cases j <;> fin_cases i <;>
    simp [Matrix.toLin'_apply', Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_six,
      tableA2, quotientA2]
  · linear_combination (-t - t ^ 3) * hchar
  · linear_combination (-1 - t ^ 2) * hchar
  · linear_combination (-2 * t ^ 2 - t ^ 3 - t ^ 4) * hchar
  · linear_combination (-t - t ^ 2 - t ^ 3) * hchar
  · linear_combination (-t - 2 * t ^ 2 - t ^ 4) * hchar
  · linear_combination (-2 * t - t ^ 3) * hchar
  · linear_combination (-t ^ 2 - t ^ 4) * hchar
  · linear_combination (-t - t ^ 3) * hchar
  · linear_combination (-t + t ^ 2 - 2 * t ^ 3 + t ^ 4 - t ^ 5) * hchar
  · linear_combination (-t ^ 2 + t ^ 3 - t ^ 4) * hchar
  · linear_combination (-t ^ 3 - t ^ 5) * hchar
  · linear_combination (-t ^ 2 - t ^ 4) * hchar

private def tableP2 : Fin 6 → Fin 6 → ZMod 2 :=
  ![![1, 0, 0, 1, 1, 1],
    ![0, 1, 0, 1, 1, 0],
    ![0, 0, 1, 0, 1, 1],
    ![0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 1]]

private def quotientP2 (x : L2) : Fin 6 → Fin 2 → L2 :=
  ![![0, 1],
    ![1 + x, 0],
    ![0, 1 + x],
    ![1 + x + x ^ 2, x],
    ![x ^ 2, 1 + x + x ^ 2],
    ![x + x ^ 2 + x ^ 3, x ^ 2]]

set_option maxHeartbeats 1200000 in
-- The six column identities are each checked in their two Laurent coordinates.
private theorem blockP2 (j : Fin 6) :
    ∃ v : Fin 2 → L2, ((T 1 : L2) ^ 3 • (conjugator : Matrix (Fin 2) (Fin 2) L2)).toLin' (blockVector (F := ZMod 2) 0 j) =
      (∑ i : Fin 6, tableP2 j i • blockVector (F := ZMod 2) 0 i) + w2.toLaurent • v := by
  refine ⟨quotientP2 (T 1) j, ?_⟩
  funext i
  have hchar : (2 : L2) = 0 := by simpa only [Nat.cast_ofNat] using char_laurent 2
  simp only [conjugator, blockVector, w2, map_add, map_mul, map_pow,
    toLaurent_X, toLaurent_C]
  generalize (T 1 : L2) = t
  fin_cases j <;> fin_cases i <;>
    simp [Matrix.toLin'_apply', Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_six,
      tableP2, quotientP2]
  · linear_combination (-t ^ 2) * hchar
  · linear_combination (-t - t ^ 2) * hchar
  · linear_combination (-t - t ^ 2 - t ^ 3) * hchar
  · linear_combination (-t) * hchar
  · linear_combination (-t ^ 2) * hchar
  · linear_combination (-t - t ^ 2 - t ^ 3) * hchar
  · linear_combination (-t - t ^ 2 - t ^ 3 - t ^ 4) * hchar
  · linear_combination (-t - t ^ 3) * hchar
  · linear_combination (-t ^ 2 - t ^ 4) * hchar
  · linear_combination (-t - t ^ 2 - t ^ 3 - t ^ 4) * hchar
  · linear_combination (-t ^ 2 - t ^ 3 - t ^ 4 - t ^ 5) * hchar
  · linear_combination (-t ^ 2 - t ^ 4) * hchar
private def w3 : (ZMod 3)[X] := X ^ 3 + C 0 * X ^ 2 + C (-1) * X + C (-1)

private def tableA3 : Fin 6 → Fin 6 → ZMod 3 :=
  ![![1, 0, 0, 1, 0, 1],
    ![0, 1, 0, 2, 1, 2],
    ![0, 0, 1, 1, 2, 0],
    ![0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 1]]

private def quotientA3 (x : L3) : Fin 6 → Fin 2 → L3 :=
  ![![1 + x, 1],
    ![2 + 2 * x, 2],
    ![1 + x + x ^ 2, 1 + x],
    ![2 * x, 2],
    ![x + 2 * x ^ 2 + x ^ 3, 2 * x + x ^ 2],
    ![2 * x ^ 2, 2 * x]]

set_option maxHeartbeats 1200000 in
-- The six column identities are each checked in their two Laurent coordinates.
private theorem blockA3 (j : Fin 6) :
    ∃ v : Fin 2 → L3, (forward ((T 1 : L3) + LaurentPolynomial.C (-1 : ZMod 3))).toLin' (blockVector (F := ZMod 3) (-1) j) =
      (∑ i : Fin 6, tableA3 j i • blockVector (F := ZMod 3) (-1) i) + w3.toLaurent • v := by
  refine ⟨quotientA3 (T 1) j, ?_⟩
  funext i
  have hchar : (3 : L3) = 0 := by simpa only [Nat.cast_ofNat] using char_laurent 3
  simp only [forward, topLeft, offDiag, bottomRight, blockVector, w3, map_add, map_mul, map_pow,
    toLaurent_X, toLaurent_C]
  generalize (T 1 : L3) = t
  fin_cases j <;> fin_cases i <;>
    simp [Matrix.toLin'_apply', Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_six,
      tableA3, quotientA3, LaurentPolynomial.smul_eq_C_mul, map_ofNat]
  · linear_combination (1 + t ^ 2 - t ^ 3) * hchar
  · linear_combination (t - t ^ 2) * hchar
  · linear_combination (2 + 3 * t - t ^ 2 - t ^ 4) * hchar
  · linear_combination (2 - t ^ 3) * hchar
  · linear_combination (1 + t - t ^ 2 + t ^ 3 - t ^ 4) * hchar
  · linear_combination (2 - t + t ^ 2 - t ^ 3) * hchar
  · linear_combination (2 * t - t ^ 2 + t ^ 3 - t ^ 4) * hchar
  · linear_combination (2 - t + t ^ 2 - t ^ 3) * hchar
  · linear_combination (-t + 4 * t ^ 2 - 3 * t ^ 3 + 3 * t ^ 4 - 2 * t ^ 5) * hchar
  · linear_combination (2 * t - 2 * t ^ 2 + 3 * t ^ 3 - 2 * t ^ 4) * hchar
  · linear_combination (2 * t ^ 2 - t ^ 3 + t ^ 4 - t ^ 5) * hchar
  · linear_combination (2 * t - t ^ 2 + t ^ 3 - t ^ 4) * hchar

private def tableP3 : Fin 6 → Fin 6 → ZMod 3 :=
  ![![2, 0, 0, 1, 2, 1],
    ![0, 2, 0, 1, 2, 0],
    ![0, 0, 2, 0, 1, 2],
    ![0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 1]]

private def quotientP3 (x : L3) : Fin 6 → Fin 2 → L3 :=
  ![![0, 1 + x + x ^ 3],
    ![1 + x + x ^ 2 + x ^ 4, 0],
    ![0, 1 + x + x ^ 2 + x ^ 4],
    ![1 + x ^ 3 + 2 * x ^ 4 + x ^ 5, 2 + 2 * x + x ^ 2 + x ^ 3 + x ^ 4],
    ![2 * x + 2 * x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5, 1 + x ^ 3 + 2 * x ^ 4 + x ^ 5],
    ![x + x ^ 4 + 2 * x ^ 5 + x ^ 6, 2 * x + 2 * x ^ 2 + x ^ 3 + x ^ 4 + x ^ 5]]

set_option maxHeartbeats 1200000 in
-- The six column identities are each checked in their two Laurent coordinates.
private theorem blockP3 (j : Fin 6) :
    ∃ v : Fin 2 → L3, ((T 1 : L3) ^ 6 • (conjugator : Matrix (Fin 2) (Fin 2) L3)).toLin' (blockVector (F := ZMod 3) (-1) j) =
      (∑ i : Fin 6, tableP3 j i • blockVector (F := ZMod 3) (-1) i) + w3.toLaurent • v := by
  refine ⟨quotientP3 (T 1) j, ?_⟩
  funext i
  have hchar : (3 : L3) = 0 := by simpa only [Nat.cast_ofNat] using char_laurent 3
  simp only [conjugator, blockVector, w3, map_add, map_mul, map_pow,
    toLaurent_X, toLaurent_C]
  generalize (T 1 : L3) = t
  fin_cases j <;> fin_cases i <;>
    simp [Matrix.toLin'_apply', Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, Fin.sum_univ_six,
      tableP3, quotientP3, LaurentPolynomial.smul_eq_C_mul, map_ofNat]
  · linear_combination (t - t ^ 2) * hchar
  · linear_combination (2) * hchar
  · linear_combination (1 + t) * hchar
  · linear_combination (1 - t) * hchar
  · linear_combination (t - t ^ 2) * hchar
  · linear_combination (1 + t) * hchar
  · linear_combination (1 + t ^ 4 + t ^ 5 - t ^ 7) * hchar
  · linear_combination (1 + t + t ^ 2 - t ^ 6) * hchar
  · linear_combination (t + t ^ 2 + t ^ 3 - t ^ 7) * hchar
  · linear_combination (1 + t ^ 4 + t ^ 5 - t ^ 7) * hchar
  · linear_combination (t + t ^ 5 + t ^ 6 - t ^ 8) * hchar
  · linear_combination (t + t ^ 2 + t ^ 3 - t ^ 7) * hchar

private theorem offDiag_ne_zero {p : ℕ} [Fact p.Prime] (d : ZMod p)
    (hd : ((1 + d) - 1 + (1 + d) ^ 2 : ZMod p) ≠ 0) :
    offDiag ((T 1 : LaurentPolynomial (ZMod p)) + LaurentPolynomial.C d) ≠ 0 := by
  let e := LaurentPolynomial.eval₂ (RingHom.id (ZMod p)) (1 : (ZMod p)ˣ)
  intro h
  apply hd
  have he := congrArg e h
  simpa [e, offDiag, LaurentPolynomial.eval₂_T, LaurentPolynomial.eval₂_C] using he

private theorem case_two : SixPeriodicReversal (ZMod 2) := by
  have hchar : (2 : L2) = 0 := char_laurent 2
  have hd : w2.Monic ∧ w2.natDegree = 3 := cubic_coefficients 1 0 1
  have hirr : Irreducible w2 := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · simp [hd.2]
    · intro t
      simp only [IsRoot.def, w2, eval_add, eval_mul, eval_pow, eval_X, eval_C]
      fin_cases t <;> decide
  refine construct 1 0 1 0 3 hirr (by decide) hd.1 hd.2 ?_ ?_
    (offDiag_ne_zero 0 (by decide)) (fun i j => tableA2 j i) (fun i j => tableP2 j i)
    ?_ ?_ blockA2 blockP2
  · change topLeft ((T 1 : L2) + LaurentPolynomial.C (0 : ZMod 2)) +
      bottomRight ((T 1 : L2) + LaurentPolynomial.C (0 : ZMod 2)) = (2 + X * w2).toLaurent
    simp only [topLeft, bottomRight, w2, map_add, map_mul, map_pow, map_ofNat,
      toLaurent_X, map_zero, map_one, add_zero, zero_mul, one_mul]
    generalize (T 1 : L2) = t
    linear_combination (-t + t ^ 2 - t ^ 3) * hchar
  · let x : L2 := T 1
    have hx : x * T (-1) = 1 := x_mul_xinv
    have hne : x ≠ 0 := (LaurentPolynomial.isUnit_T 1).ne_zero
    let r := offDiag x
    let δ := bottomRight x - topLeft x
    have h : x ^ 2 * r + (x + 1) * δ = x := by
      dsimp only [r, δ, offDiag, bottomRight, topLeft]
      linear_combination (-x ^ 2 - x ^ 3 - x ^ 4) * hchar
    simp only [map_zero, add_zero]
    refine ⟨x, (x + 1) * T (-1), ?_⟩
    apply mul_left_cancel₀ hne
    change x * (x * r + ((x + 1) * T (-1)) * δ) = x * 1
    linear_combination h + ((x + 1) * δ) * hx
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [tableA2, tableP2]
  · intro i
    fin_cases i <;> rfl

private theorem case_three : SixPeriodicReversal (ZMod 3) := by
  have hchar : (3 : L3) = 0 := char_laurent 3
  have hd : w3.Monic ∧ w3.natDegree = 3 := cubic_coefficients (-1) (-1) 0
  have hirr : Irreducible w3 := by
    apply irreducible_of_degree_le_three_of_not_isRoot
    · simp [hd.2]
    · intro t
      simp only [IsRoot.def, w3, eval_add, eval_mul, eval_pow, eval_X, eval_C]
      fin_cases t <;> decide
  refine construct (-1) (-1) 0 (-1) 6 hirr (by decide) hd.1 hd.2 ?_ ?_
    (offDiag_ne_zero (-1) (by decide)) (fun i j => tableA3 j i) (fun i j => tableP3 j i)
    ?_ ?_ blockA3 blockP3
  · change topLeft ((T 1 : L3) + LaurentPolynomial.C (-1 : ZMod 3)) +
      bottomRight ((T 1 : L3) + LaurentPolynomial.C (-1 : ZMod 3)) = (2 + X * w3).toLaurent
    simp only [topLeft, bottomRight, w3, map_add, map_mul, map_pow, map_ofNat,
      toLaurent_X, map_zero, map_one, map_neg, add_zero, zero_mul]
    generalize (T 1 : L3) = t
    linear_combination (-t + 2 * t ^ 2 - t ^ 3) * hchar
  · refine ⟨(T 1 : L3) ^ 2 + T 1 + 1, T 1, ?_⟩
    simp only [offDiag, bottomRight, topLeft, map_neg, map_one]
    generalize (T 1 : L3) = t
    linear_combination -hchar
  · intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [tableA3, tableP3]
  · intro i
    fin_cases i <;> rfl

/-- Both fields left open in the paragraph following Nhan's Theorem A admit six-periodic
triangular witnesses with exclusion in the entire column-finite group. -/
theorem result : SixPeriodicReversal (ZMod 2) ∧ SixPeriodicReversal (ZMod 3) :=
  ⟨case_two, case_three⟩

end SmallFieldTriangularReversibility
