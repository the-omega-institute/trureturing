/- GID: D5/S3/LinearAlgebra/Matrix/Toeplitz/VandermondeConfluence
   generality: G
   mirror-B: D5/B/S3/LinearAlgebra/Matrix/Toeplitz/VandermondeConfluence
   mirror-E: none(waiver:registration-pending)
   anchors: []
   utility: none
   digest: The confluent Vandermonde determinant and its first nonzero coefficient. -/

import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.PowerSeries.Exp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Factorial.BigOperators

set_option autoImplicit false
set_option relaxedAutoImplicit false

section

/-! Low-degree coefficients for a mixed ordinary and exponential Vandermonde matrix. -/

open scoped BigOperators Nat
open Finset Matrix Polynomial

namespace ConfluentVandermonde

/-- Determinants of evaluations of consecutive-degree monic polynomials. -/
private theorem det_monic_evaluations {R : Type*} [CommRing R] {n : ℕ}
    (x : Fin n → R) (p : Fin n → R[X]) (hdeg : ∀ j, (p j).natDegree = j)
    (hmonic : ∀ j, (p j).Monic) :
    (Matrix.of fun i j => (p j).eval (x i)).det = (vandermonde x).det := by
  have h : Matrix.of (fun i j => (p j).eval (x i)) =
      vandermonde x * Matrix.of (fun (i j : Fin n) => (p j).coeff i) := by
    ext i j
    change (p j).eval (x i) = _
    have hj : (p j).natDegree < n := hdeg j ▸ j.isLt
    rw [Matrix.mul_apply, eval_eq_sum_range' hj]
    simp only [vandermonde_apply, Matrix.of_apply]
    simpa only [mul_comm] using
      (Fin.sum_univ_eq_sum_range (fun a => (p j).coeff a * x i ^ a) n).symm
  rw [h, det_mul, det_matrixOfPolynomials p hdeg hmonic, mul_one]

section Factorial

variable {K : Type*} [Field K] [CharZero K]

/-- The entry is zero when the factorial index would be negative. -/
noncomputable def reciprocalFactorial (s k : ℕ) : Matrix (Fin k) (Fin k) K :=
  Matrix.of fun b c => if (b : ℕ) ≤ s + c then (↑((s + (c : ℕ) - b)!) : K)⁻¹ else 0

/-- The distinct-node Vandermonde divided by the column factorials. -/
private theorem det_reciprocalFactorial (s k : ℕ) :
    (reciprocalFactorial s k : Matrix (Fin k) (Fin k) K).det =
      (∏ i : Fin k, (∏ j ∈ Ioi i, ((Fin.val j : K) - (Fin.val i : K)))) /
        ∏ i : Fin k, (↑((s + (i : ℕ))!) : K) := by
  let x (i : Fin k) : K := ↑(s + (i : ℕ))
  let p (j : Fin k) := descPochhammer K j
  have he : Matrix.of (fun i j => (p j).eval (x i)) =
      Matrix.of (fun (i j : Fin k) =>
        (↑((s + (i : ℕ))!) : K) * reciprocalFactorial s k j i) := by
    ext i j
    simp only [Matrix.of_apply, p, x, descPochhammer_eval_eq_descFactorial, reciprocalFactorial]
    split_ifs with h
    · have hn : (↑((s + (i : ℕ) - j)!) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      rw [eq_mul_inv_iff_mul_eq₀ hn, ← Nat.cast_mul, Nat.mul_comm,
        Nat.factorial_mul_descFactorial h]
    · rw [Nat.descFactorial_eq_zero_iff_lt.mpr (Nat.lt_of_not_ge h)]
      simp
  have hdet := det_monic_evaluations x p
    (fun j => descPochhammer_natDegree _ _) (fun j => monic_descPochhammer _ _)
  rw [he] at hdet
  change (Matrix.of (fun (i j : Fin k) =>
    (↑((s + (i : ℕ))!) : K) * (reciprocalFactorial s k : Matrix _ _ K)ᵀ i j)).det = _ at hdet
  rw [det_mul_column (fun i : Fin k => (↑((s + (i : ℕ))!) : K))
    ((reciprocalFactorial s k : Matrix _ _ K)ᵀ), Matrix.det_transpose, Matrix.det_vandermonde] at hdet
  have hn : (∏ i : Fin k, (↑((s + (i : ℕ))!) : K)) ≠ 0 := by
    exact Finset.prod_ne_zero_iff.mpr (fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  apply (eq_div_iff hn).2
  have hdiff (i j : Fin k) : x j - x i = (j.val : K) - (i.val : K) := by
    simp [x, Nat.cast_add]
  simp only [hdiff] at hdet
  simpa only [mul_comm] using hdet

end Factorial

private theorem det_reciprocalFactorial_ne_zero {K : Type*} [Field K] [CharZero K] (s k : ℕ) :
    (reciprocalFactorial s k : Matrix (Fin k) (Fin k) K).det ≠ 0 := by
  rw [det_reciprocalFactorial (K := K) s k]
  apply div_ne_zero
  · apply Finset.prod_ne_zero_iff.mpr
    intro i _
    apply Finset.prod_ne_zero_iff.mpr
    intro j hj
    apply sub_ne_zero.mpr
    exact_mod_cast (show (i : ℕ) < (j : ℕ) from (mem_Ioi.mp hj : i < j)).ne'
  · exact Finset.prod_ne_zero_iff.mpr fun i _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)

end ConfluentVandermonde

end

section

open scoped BigOperators Nat
open Finset Matrix PowerSeries

namespace ConfluentVandermonde

variable {K : Type*} [Field K] [CharZero K]

/-- The formal exponential with linear argument `x * X`. -/
noncomputable def expLinear (x : K) : PowerSeries K :=
  rescale x (PowerSeries.exp K)

@[simp] private theorem coeff_expLinear (x : K) (d : ℕ) :
    coeff d (expLinear x) = x ^ d * (↑(d !) : K)⁻¹ := by
  simp [expLinear, coeff_rescale, coeff_exp]

private theorem coeff_mul_const (x : K) (b d : ℕ) :
    coeff d (C (x ^ b) * expLinear x) = x ^ (b + d) * (↑(d !) : K)⁻¹ := by
  rw [coeff_C_mul, coeff_expLinear, pow_add, mul_assoc]

/-- The square Vandermonde with the last `k` columns multiplied entrywise by
the exponential of their node. Columns are ordered by the ordinary block first. -/
noncomputable def mixedVandermonde {s k : ℕ} (y : Fin (s + k) → K) :
    Matrix (Fin (s + k)) (Fin (s + k)) (PowerSeries K) :=
  Matrix.of fun i j => match (finSumFinEquiv.symm j : Fin s ⊕ Fin k) with
    | .inl b => C (y i ^ (b : ℕ))
    | .inr b => C (y i ^ (b : ℕ)) * expLinear (y i)

@[simp] private theorem mixedVandermonde_left {s k : ℕ} (y : Fin (s + k) → K)
    (i : Fin (s + k)) (b : Fin s) :
    mixedVandermonde y i (finSumFinEquiv (.inl b)) = C (y i ^ (b : ℕ)) := by
  simp [mixedVandermonde]

@[simp] private theorem mixedVandermonde_right {s k : ℕ} (y : Fin (s + k) → K)
    (i : Fin (s + k)) (b : Fin k) :
    mixedVandermonde y i (finSumFinEquiv (.inr b)) =
      C (y i ^ (b : ℕ)) * expLinear (y i) := by
  simp [mixedVandermonde]

/-- The coefficient of a determinant after shifts in the rows and columns.
The entrywise shift hypothesis is witnessed by the entries of `B`. -/
private theorem det_shift {R : Type*} [CommRing R] {k : ℕ}
    (A B : Matrix (Fin k) (Fin k) (PowerSeries R))
    (s : ℕ) (h : ∀ c b, A c b * X ^ (b : ℕ) = X ^ (s + (c : ℕ)) * B c b) :
    A.det = X ^ (s * k) * B.det := by
  have hm : Matrix.of (fun c b => A c b * X ^ (b : ℕ)) =
      Matrix.of (fun (c b : Fin k) => X ^ (s + (c : ℕ)) * B c b) := Matrix.ext h
  have hd := congrArg Matrix.det hm
  simp only [mul_comm (A _ _) (X ^ _)] at hd
  rw [det_mul_row (fun b : Fin k => X ^ (b : ℕ)) A,
      det_mul_column (fun c : Fin k => X ^ (s + (c : ℕ))) B] at hd
  simp only [pow_add, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, ← pow_mul] at hd
  rw [mul_comm (X ^ (s * k)), mul_assoc] at hd
  simp only [Finset.prod_pow_eq_pow_sum] at hd
  exact PowerSeries.X_pow_mul_cancel hd

/-- The power series determinant has no terms below `s*k`. Its coefficient
there is the ordinary Vandermonde times the reciprocal-factorial determinant. -/
private theorem coeff_det_mixedVandermonde {s k : ℕ} (y : Fin (s + k) → K)
    (hy : Function.Injective y) (d : ℕ) (hd : d ≤ s * k) :
    coeff d (mixedVandermonde y).det =
      if d = s * k then (vandermonde y).det * (reciprocalFactorial s k : Matrix _ _ K).det
      else 0 := by
  let V := vandermonde y
  let N := V⁻¹.map C * mixedVandermonde y
  let e : Fin s ⊕ Fin k ≃ Fin (s + k) := finSumFinEquiv
  let A := N.submatrix (fun c : Fin k => e (.inr c)) (fun b : Fin k => e (.inr b))
  have hunit : IsUnit V.det := isUnit_iff_ne_zero.mpr (det_vandermonde_ne_zero_iff.mpr hy)
  have hleft (i : Fin (s + k)) (b : Fin s) : N i (e (.inl b)) = (1 : Matrix _ _ _) i (e (.inl b)) := by
    have hN := congrArg (fun M : Matrix (Fin (s + k)) (Fin (s + k)) K => C (M i (e (.inl b))))
      (V.nonsing_inv_mul hunit)
    calc
      N i (e (.inl b)) = C ((V⁻¹ * V) i (e (.inl b))) := by
        simp only [N, Matrix.mul_apply, Matrix.map_apply,
          V, vandermonde_apply, e, finSumFinEquiv_apply_left, Fin.val_castAdd,
          map_sum, map_mul]
        apply Finset.sum_congr rfl
        intro u _
        rw [← finSumFinEquiv_apply_left, mixedVandermonde_left (s := s) (k := k)]
      _ = _ := by simpa [Matrix.one_apply, apply_ite] using hN
  have hcoeff (i : Fin (s + k)) (b : Fin k) (t : ℕ) (ht : (b : ℕ) + t < s + k) :
      coeff t (N i (e (.inr b))) =
        if (i : ℕ) = (b : ℕ) + t then (↑(t !) : K)⁻¹ else 0 := by
    let j : Fin (s + k) := ⟨(b : ℕ) + t, ht⟩
    have hN := congrArg (fun M : Matrix (Fin (s + k)) (Fin (s + k)) K => M i j)
      (V.nonsing_inv_mul hunit)
    change (∑ u, V⁻¹ i u * y u ^ ((b : ℕ) + t)) = _ at hN
    simp only [N, Matrix.mul_apply, Matrix.map_apply, map_sum,
      mixedVandermonde_right (s := s) (k := k) y, e]
    have hsum : (∑ u, coeff t (C (V⁻¹ i u) * (C (y u ^ (b : ℕ)) * expLinear (y u)))) =
        (∑ u, V⁻¹ i u * y u ^ ((b : ℕ) + t)) * (↑(t !) : K)⁻¹ := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro u _
      rw [coeff_C_mul, coeff_mul_const, mul_assoc]
    rw [hsum, hN, Matrix.one_apply]
    by_cases hij : (i : ℕ) = (b : ℕ) + t
    · have hi : i = j := Fin.ext hij
      rw [ite_eq_left hi, ite_eq_left hij, one_mul]
    · have hi : i ≠ j := fun h => hij (congrArg Fin.val h)
      simp only [hi, hij, ↓reduceIte, zero_mul]
  have hblock : N.det = A.det := by
    rw [← det_submatrix_equiv_self e N]
    have hsplit : N.submatrix e e = fromBlocks (1 : Matrix (Fin s) (Fin s) (PowerSeries K))
        (N.submatrix (fun c : Fin s => e (.inl c)) (fun b : Fin k => e (.inr b))) 0 A := by
      apply Matrix.ext
      intro i j
      cases i <;> cases j <;>
        simp only [Matrix.submatrix_apply, fromBlocks_apply₁₁, fromBlocks_apply₁₂,
          fromBlocks_apply₂₁, fromBlocks_apply₂₂, A, hleft] <;>
        simp [Matrix.one_apply]
    rw [hsplit, det_fromBlocks_zero₂₁, det_one, one_mul]
  let B : Matrix (Fin k) (Fin k) (PowerSeries K) := Matrix.of fun c b =>
    PowerSeries.mk fun t => coeff (t + (s + (c : ℕ))) (A c b * X ^ (b : ℕ))
  have hshift (c b : Fin k) :
      A c b * X ^ (b : ℕ) = X ^ (s + (c : ℕ)) * B c b := by
    ext t
    rw [coeff_X_pow_mul']
    split_ifs with ht
    · simp only [B, Matrix.of_apply, coeff_mk, Nat.sub_add_cancel ht]
    · rw [coeff_mul_X_pow']
      split_ifs with hb
      · have hl : (b : ℕ) + (t - b) < s + k := by omega
        have hn : (e (Sum.inr c) : ℕ) ≠ (b : ℕ) + (t - b) := by
          simp [e]
          omega
        exact (hcoeff _ b _ hl).trans (ite_eq_right hn)
      · rfl
  have hconst : B.map constantCoeff = (reciprocalFactorial s k : Matrix _ _ K)ᵀ := by
    ext c b
    simp only [Matrix.map_apply, ← coeff_zero_eq_constantCoeff_apply, B, Matrix.of_apply,
      coeff_mk, zero_add, coeff_mul_X_pow', transpose_apply, reciprocalFactorial]
    split_ifs with hbc
    · have hl : (b : ℕ) + (s + (c : ℕ) - b) < s + k := by omega
      have heq : (e (Sum.inr c) : ℕ) = (b : ℕ) + (s + (c : ℕ) - b) := by
        simp [e]
        omega
      exact (hcoeff _ b _ hl).trans (ite_eq_left heq)
    · rfl
  have hV : V.map C * N = mixedVandermonde y := by
    dsimp only [N]
    rw [← Matrix.mul_assoc, ← Matrix.map_mul (f := C), V.mul_nonsing_inv hunit,
      Matrix.map_one _ (map_zero C) (map_one C), Matrix.one_mul]
  have hdetV : (V.map C).det = C V.det := (RingHom.map_det (C (R := K)) V).symm
  have hdetB : constantCoeff B.det = (B.map constantCoeff).det :=
    RingHom.map_det constantCoeff B
  rw [← hV, det_mul, hdetV, hblock, det_shift A B s hshift, coeff_C_mul, coeff_X_pow_mul']
  by_cases hx : d = s * k
  · subst d
    simp only [le_refl, ↓reduceIte, tsub_self, coeff_zero_eq_constantCoeff_apply,
      hdetB, hconst, det_transpose, V]
  · simp [hx, show ¬s * k ≤ d by omega]

/-- Equation (11) for the determinant quotient, with all lower degrees zero. -/
private theorem coeff_mixedVandermonde_quotient {s k : ℕ} (y : Fin (s + k) → K)
    (hy : Function.Injective y) (d : ℕ) (hd : d ≤ s * k) :
    coeff d (C ((vandermonde y).det⁻¹) * (mixedVandermonde y).det) =
      if d = s * k then (reciprocalFactorial s k : Matrix _ _ K).det else 0 := by
  rw [coeff_C_mul, coeff_det_mixedVandermonde y hy d hd]
  split_ifs
  · rw [← mul_assoc, inv_mul_cancel₀ (det_vandermonde_ne_zero_iff.mpr hy), one_mul]
  · rw [mul_zero]

end ConfluentVandermonde

end

section

open scoped BigOperators Nat
open Finset Matrix PowerSeries

namespace ConfluentVandermonde

variable {K : Type*} [Field K] [CharZero K]

private theorem det_vandermonde_split {R : Type*} [CommRing R] {s k : ℕ}
    (y : Fin (s + k) → R) :
    (vandermonde y).det =
      (vandermonde (fun i : Fin s => y (Fin.castAdd k i))).det *
      (vandermonde (fun j : Fin k => y (Fin.natAdd s j))).det *
      ∏ j : Fin k, ∏ i : Fin s, (y (Fin.natAdd s j) - y (Fin.castAdd k i)) := by
  simp only [det_vandermonde, ← filter_lt_eq_Ioi, Finset.prod_filter]
  rw [Fin.prod_univ_add]
  simp only [Fin.prod_univ_add, Fin.lt_def, Fin.val_castAdd, Fin.val_natAdd,
    Nat.add_lt_add_iff_left]
  have hleft (i : Fin s) (j : Fin k) : (i : ℕ) < s + (j : ℕ) := by omega
  have hright (i : Fin s) (j : Fin k) : ¬s + (j : ℕ) < (i : ℕ) := by omega
  simp only [hleft, hright, ite_true, ite_false, Finset.prod_const_one,
    one_mul, Finset.prod_mul_distrib, mul_assoc]
  rw [Finset.prod_comm (s := (univ : Finset (Fin s))) (t := (univ : Finset (Fin k)))
    (f := fun i j => y (Fin.natAdd s j) - y (Fin.castAdd k i))]
  ac_rfl

private noncomputable def splitRows {s k : ℕ} (y : Fin (s+k) → K)
    (S : Finset (Fin (s+k))) :
    Matrix (Fin (s+k)) (Fin (s+k)) (PowerSeries K) :=
  Matrix.of fun i j => match (finSumFinEquiv.symm j : Fin s ⊕ Fin k) with
    | .inl b => if i ∉ S then C (y i ^ (b : ℕ)) else 0
    | .inr b => if i ∈ S then C (y i ^ (b : ℕ)) * expLinear (y i) else 0

private theorem splitRows_left {s k : ℕ} (y : Fin (s + k) → K)
    (S : Finset (Fin (s + k))) (i : Fin (s + k)) (b : Fin s) :
    splitRows y S i (finSumFinEquiv (.inl b)) =
      if i ∉ S then C (y i ^ (b : ℕ)) else 0 := by
  simp [splitRows]

private theorem splitRows_right {s k : ℕ} (y : Fin (s + k) → K)
    (S : Finset (Fin (s + k))) (i : Fin (s + k)) (b : Fin k) :
    splitRows y S i (finSumFinEquiv (.inr b)) =
      if i ∈ S then C (y i ^ (b : ℕ)) * expLinear (y i) else 0 := by
  simp [splitRows]

private theorem det_splitRows_eq_zero {s k : ℕ} (y : Fin (s+k) → K)
    (S : Finset (Fin (s+k))) (hS : S.card ≠ k) : (splitRows y S).det = 0 := by
  classical
  let e : Fin s ⊕ Fin k ≃ Fin (s+k) := finSumFinEquiv
  rw [det_apply']
  refine Finset.sum_eq_zero fun σ _ => ?_
  by_contra h
  have hentry (j : Fin (s+k)) : splitRows y S (σ j) j ≠ 0 := by
    intro hz
    have hp : (∏ i, splitRows y S (σ i) i) = 0 :=
      Finset.prod_eq_zero (f := fun i => splitRows y S (σ i) i) (Finset.mem_univ j) hz
    exact h (by rw [hp, mul_zero])
  have hl (b : Fin s) : σ (e (.inl b)) ∈ Sᶜ := by
    have hn := hentry (e (.inl b))
    by_contra hb
    rw [show e = finSumFinEquiv from rfl, splitRows_left (s := s) (k := k)] at hn
    have hmem : σ (finSumFinEquiv (Sum.inl b : Fin s ⊕ Fin k)) ∈ S :=
      Finset.notMem_compl.mp hb
    exact hn (by simp only [hmem, not_true_eq_false, ↓reduceIte])
  have hr (b : Fin k) : σ (e (.inr b)) ∈ S := by
    have hn := hentry (e (.inr b))
    by_contra hb
    rw [show e = finSumFinEquiv from rfl, splitRows_right (s := s) (k := k)] at hn
    change σ (finSumFinEquiv (Sum.inr b : Fin s ⊕ Fin k)) ∉ S at hb
    exact hn (by simp only [hb, ↓reduceIte])
  have hs := Fintype.card_le_of_injective
    (fun b : Fin s => (⟨σ (e (.inl b)), hl b⟩ : ↥Sᶜ))
    (fun a b h => Sum.inl.inj (e.injective (σ.injective (congrArg Subtype.val h))))
  have hk := Fintype.card_le_of_injective
    (fun b : Fin k => (⟨σ (e (.inr b)), hr b⟩ : ↥S))
    (fun a b h => Sum.inr.inj (e.injective (σ.injective (congrArg Subtype.val h))))
  simp only [Fintype.card_coe, Finset.card_compl, Fintype.card_fin] at hs hk
  have hle : S.card ≤ s + k := by simpa using Finset.card_le_univ S
  exact hS (by omega)

private theorem expLinear_sum {ι : Type*} (S : Finset ι) (y : ι → K) :
    expLinear (∑ i ∈ S, y i) = ∏ i ∈ S, expLinear (y i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [expLinear]
  | insert a S ha ih =>
      rw [sum_insert ha, prod_insert ha, ← ih]
      exact (PowerSeries.exp_mul_exp_eq_exp_add (y a) _).symm

set_option maxHeartbeats 500000 in
private theorem det_splitRows_mul_cross {s k : ℕ} (y : Fin (s+k) → K)
    (S : Finset (Fin (s+k))) (hS : S.card = k) :
    C (∏ i ∈ S, ∏ j ∈ Sᶜ, (y i - y j)) * (splitRows y S).det =
      C (vandermonde y).det * expLinear (∑ i ∈ S, y i) := by
  classical
  let e : Fin s ⊕ Fin k ≃ Fin (s+k) := finSumFinEquiv
  have hs : Sᶜ.card = s := by simp [Finset.card_compl, hS]
  let L : Fin s ≃ ↥Sᶜ := (Fintype.equivFinOfCardEq ((Fintype.card_coe Sᶜ).trans hs)).symm
  let R : Fin k ≃ ↥S := (Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hS)).symm
  let g₁ : ↥S ≃ {i // i ∉ Sᶜ} :=
    Equiv.subtypeEquivRight (by simp)
  let g : Fin s ⊕ Fin k ≃ Fin (s+k) :=
    (Equiv.sumCongr L (R.trans g₁)).trans
      (Equiv.sumCompl (fun i => i ∈ Sᶜ))
  -- Group the ordinary rows first and the exponential rows last.
  let σ : Equiv.Perm (Fin (s+k)) := e.symm.trans g
  let V₀ : Matrix (Fin s) (Fin s) K := vandermonde fun i => y (L i)
  let V₁ : Matrix (Fin k) (Fin k) K := vandermonde fun i => y (R i)
  have hg₀ (i : Fin s) : g (.inl i) = (L i : Fin (s+k)) := rfl
  have hg₁ (i : Fin k) : g (.inr i) = (R i : Fin (s+k)) := rfl
  have hblocks : (splitRows y S).submatrix g e =
      fromBlocks (V₀.map C) 0 0
        (Matrix.of (fun i j => expLinear (y (R i)) * C (V₁ i j))) := by
    have hL (i : Fin s) : (L i : Fin (s+k)) ∉ S :=
      Finset.mem_compl.mp (L i).property
    have hR (i : Fin k) : (R i : Fin (s+k)) ∈ S := (R i).property
    apply Matrix.ext
    intro i j
    cases i <;> cases j <;>
      simp only [e, Matrix.submatrix_apply, hg₀, hg₁, splitRows_left (s := s) (k := k),
        splitRows_right (s := s) (k := k), fromBlocks_apply₁₁, fromBlocks_apply₁₂,
        fromBlocks_apply₂₁, fromBlocks_apply₂₂, hL, hR, not_true_eq_false,
        ↓reduceIte, Matrix.zero_apply, Matrix.map_apply, Matrix.of_apply, V₀, V₁,
        vandermonde_apply, not_false_eq_true]; rw [mul_comm]
  have hdet :
      ((splitRows y S).submatrix g e).det =
        C (V₀.det * V₁.det) * expLinear (∑ i ∈ S, y i) := by
    rw [hblocks, det_fromBlocks_zero₂₁]
    change (V₀.map C).det *
      (Matrix.of (fun i j => expLinear (y (R i)) * (V₁.map C) i j)).det = _
    rw [det_mul_column (fun i => expLinear (y (R i))) (V₁.map C)]
    have mapD₀ : (V₀.map C).det = C V₀.det := (RingHom.map_det (C (R := K)) V₀).symm
    have mapD₁ : (V₁.map C).det = C V₁.det := (RingHom.map_det (C (R := K)) V₁).symm
    have hprod : (∏ i, expLinear (y (R i))) = ∏ i ∈ S, expLinear (y i) :=
      (Fintype.prod_equiv R (fun i => expLinear (y (R i)))
        (fun i => expLinear (y i)) (fun _ => rfl)).trans (Finset.prod_coe_sort S (fun i => expLinear (y i)))
    rw [mapD₀, mapD₁, hprod, map_mul, expLinear_sum]
    ac_rfl
  have hv : vandermonde (y ∘ σ) = (vandermonde y).submatrix σ id := rfl
  have hcross : (vandermonde (y ∘ σ)).det =
      V₀.det * V₁.det * ∏ i ∈ S, ∏ j ∈ Sᶜ, (y i - y j) := by
    rw [det_vandermonde_split]
    have hL (i : Fin s) : σ (Fin.castAdd k i) = (L i : Fin (s+k)) := by
      simpa [σ, e, ← finSumFinEquiv_apply_left] using hg₀ i
    have hR (i : Fin k) : σ (Fin.natAdd s i) = (R i : Fin (s+k)) := by
      simpa [σ, e, ← finSumFinEquiv_apply_right] using hg₁ i
    simp only [Function.comp_apply, hL, hR]
    congr 1
    calc
      _ = ∏ i : S, ∏ j ∈ Sᶜ, (y i - y j) := by
        refine Fintype.prod_equiv R _ _ fun i => ?_
        exact (Fintype.prod_equiv L (fun j => y (R i) - y (L j))
          (fun j => y (R i) - y j) (fun _ => rfl)).trans
          (Finset.prod_coe_sort Sᶜ (fun j => y (R i) - y j))
      _ = _ := Finset.prod_coe_sort S (fun i => ∏ j ∈ Sᶜ, (y i - y j))
  have hperm :
      ((splitRows y S).submatrix g e).det =
        (Equiv.Perm.sign σ : PowerSeries K) * (splitRows y S).det := by
    rw [← det_permute σ]
    have he : (((splitRows y S).submatrix σ id).submatrix e e) =
        (splitRows y S).submatrix g e := by
      apply Matrix.ext
      intro i j
      simp only [Matrix.submatrix_apply, σ, Equiv.trans_apply, Equiv.symm_apply_apply, id_eq]
    rw [← he, det_submatrix_equiv_self]
  have hsign : (Equiv.Perm.sign σ : PowerSeries K) ≠ 0 := by
    exact (Units.map (Int.castRingHom (PowerSeries K)).toMonoidHom (Equiv.Perm.sign σ)).ne_zero
  apply mul_left_cancel₀ hsign
  rw [← mul_assoc, mul_comm (Equiv.Perm.sign σ : PowerSeries K), mul_assoc, ← hperm,
    hdet, ← mul_assoc, ← map_mul, mul_comm _ (V₀.det * V₁.det), ← hcross, hv, det_permute, map_mul]
  rw [mul_assoc]
  simp only [map_intCast]

private theorem det_mixedVandermonde_eq_sum {s k : ℕ} (y : Fin (s+k) → K) :
    (mixedVandermonde y).det =
      ∑ S ∈ (univ : Finset (Fin (s+k))).powersetCard k, (splitRows y S).det := by
  classical
  let A := splitRows y ∅
  let B := splitRows y univ
  have hAB : mixedVandermonde y = A + B := by
    ext i j
    simp only [mixedVandermonde, Matrix.add_apply, A, B, splitRows, Matrix.of_apply]
    cases (finSumFinEquiv.symm j : Fin s ⊕ Fin k) <;> simp
  have hsplit (S : Finset (Fin (s+k))) : S.piecewise B A = splitRows y S := by
    funext i j
    simp only [Finset.piecewise, A, B, splitRows, Matrix.of_apply]
    cases he : (finSumFinEquiv.symm j : Fin s ⊕ Fin k) <;>
      by_cases hi : i ∈ S <;> simp [hi, he]
  rw [hAB, add_comm A B]
  change detRowAlternating (B + A) = _
  have he := (detRowAlternating (n := Fin (s+k)) (R := PowerSeries K)).map_add_univ
    (B : Fin (s+k) → Fin (s+k) → PowerSeries K) (A : Fin (s+k) → Fin (s+k) → PowerSeries K)
  change (B + A).det = ∑ S : Finset (Fin (s+k)), Matrix.det (S.piecewise B A) at he
  change (B + A).det = _
  rw [he]
  simp_rw [hsplit]
  rw [← Finset.sum_filter_of_ne (p := fun S : Finset (Fin (s+k)) => S.card = k)
    (fun S _ h => not_not.mp (fun hs => h (det_splitRows_eq_zero y S hs)))]
  congr 1
  ext S
  simp [Finset.mem_powersetCard]

/-- The quotient is the exponential cross-difference sum over all (k)-element selections. -/
private theorem mixedVandermonde_quotient_eq_sum {s k : ℕ} (y : Fin (s+k) → K)
    (hy : Function.Injective y) :
    C ((vandermonde y).det⁻¹) * (mixedVandermonde y).det =
      ∑ S ∈ (univ : Finset (Fin (s+k))).powersetCard k,
        C ((∏ i ∈ S, ∏ j ∈ Sᶜ, (y i - y j))⁻¹) * expLinear (∑ i ∈ S, y i) := by
  classical
  rw [det_mixedVandermonde_eq_sum, mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  let a : K := ∏ i ∈ S, ∏ j ∈ Sᶜ, (y i - y j)
  have ha : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i hi =>
    Finset.prod_ne_zero_iff.mpr fun j hj =>
      sub_ne_zero.mpr fun h => (Finset.mem_compl.mp hj) (hy h ▸ hi)
  have hv := det_vandermonde_ne_zero_iff.mpr hy
  have he := det_splitRows_mul_cross y S (Finset.mem_powersetCard.mp hS).2
  change C a * (splitRows y S).det = _ at he
  have hcancel (z : K) (hz : z ≠ 0) : C z⁻¹ * C z = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hz, map_one]
  calc
    _ = C ((vandermonde y).det⁻¹) * (C a⁻¹ * (C a * (splitRows y S).det)) := by
      rw [← mul_assoc (C a⁻¹), hcancel a ha, one_mul]
    _ = _ := by
      rw [he]
      rw [mul_comm (C a⁻¹), ← mul_assoc, ← mul_assoc,
        hcancel _ hv, one_mul, mul_comm]

end ConfluentVandermonde

end

section

open scoped BigOperators Nat
open Finset Matrix PowerSeries

namespace ConfluentVandermonde

variable {K : Type*} [Field K] [CharZero K]

private theorem coeff_mul_expLinear_quotient {s k : ℕ} (y : Fin (s + k) → K)
    (hy : Function.Injective y) (g : K) (d : ℕ) (hd : d ≤ s * k) :
    coeff d (expLinear g * (C ((vandermonde y).det⁻¹) * (mixedVandermonde y).det)) =
      if d = s * k then (reciprocalFactorial s k : Matrix _ _ K).det else 0 := by
  let Q := C ((vandermonde y).det⁻¹) * (mixedVandermonde y).det
  change coeff d (expLinear g * Q) = _
  rw [coeff_mul, Finset.sum_eq_single_of_mem (0, d) (by simp)]
  · change coeff 0 (expLinear g) * coeff d Q = _
    rw [coeff_expLinear]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, mul_one, one_mul]
    exact coeff_mixedVandermonde_quotient y hy d hd
  · intro p hp hne
    have hsum : p.1 + p.2 = d := Finset.mem_antidiagonal.mp hp
    have hpos : 0 < p.1 := by
      by_contra h
      have hzero : p.1 = 0 := by omega
      exact hne (Prod.ext hzero (by omega))
    have hlt : p.2 < s * k := by omega
    have hcoeff : coeff p.2 Q = 0 := by
      simpa only [hlt.ne, ↓reduceIte] using
        coeff_mixedVandermonde_quotient y hy p.2 hlt.le
    rw [hcoeff, mul_zero]

/-- A common drift in the logarithmic derivative leaves all moments through
degree `s*k` unchanged. -/
private theorem drifted_weighted_moment {s k : ℕ} (y : Fin (s + k) → K)
    (hy : Function.Injective y) (g : K) (d : ℕ) (hd : d ≤ s * k) :
    (∑ S ∈ (univ : Finset (Fin (s + k))).powersetCard k,
      (g + ∑ i ∈ S, y i)^d * (↑(d !) : K)⁻¹ /
        (∏ i ∈ S, ∏ j ∈ Sᶜ, (y i - y j))) =
      if d = s * k then (reciprocalFactorial s k : Matrix _ _ K).det else 0 := by
  have he (x : K) : expLinear g * expLinear x = expLinear (g + x) :=
    PowerSeries.exp_mul_exp_eq_exp_add g x
  have h := coeff_mul_expLinear_quotient y hy g d hd
  rw [mixedVandermonde_quotient_eq_sum y hy, mul_sum, map_sum] at h
  convert h using 1
  apply Finset.sum_congr rfl
  intro S _
  rw [mul_left_comm (expLinear g), he, coeff_C_mul, coeff_expLinear, div_eq_mul_inv, mul_comm]

/-- The factorial form of the Vandermonde quotient at consecutive integer nodes. -/
theorem det_reciprocalFactorial_eq_prod (s k : ℕ) :
    (reciprocalFactorial s k : Matrix (Fin k) (Fin k) K).det =
      ∏ j : Fin k, ((↑(j.val !) : K) / ↑((s + j.val)!)) := by
  rw [det_reciprocalFactorial (K := K) s k, Finset.prod_div_distrib]
  congr 1
  simp only [← filter_lt_eq_Ioi, Finset.prod_filter]
  rw [Finset.prod_comm]
  simp only [← Finset.prod_filter, filter_gt_eq_Iio]
  apply Finset.prod_congr rfl
  intro j _
  calc
    (∏ i ∈ Iio j, ((j.val : K) - (i.val : K))) =
        ∏ i ∈ Finset.range j.val, ((j.val : K) - (i : K)) := by
      rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_Iio, Finset.prod_map]
      rfl
    _ = (↑(j.val !) : K) := by
      rw [Nat.factorial_eq_prod_range_add_one, Nat.cast_prod]
      rw [← Finset.prod_range_reflect (fun i => (↑(i + 1) : K)) j.val]
      apply Finset.prod_congr rfl
      intro i hi
      rw [← Nat.cast_sub (Finset.mem_range.mp hi).le]
      congr 1
      have hi' := Finset.mem_range.mp hi
      omega

/-- The leading term of the finite sum in the confluence calculation
after multiplying the common Laurent prefactor. -/
theorem leading_weighted_moment {s k : ℕ} (y : Fin (s + k) → K)
    (hy : Function.Injective y) (g B : K) (hB : B ≠ 0) :
    let lead := B * ∑ S ∈ (univ : Finset (Fin (s + k))).powersetCard k,
      (g + ∑ i ∈ S, y i)^(s*k) * (↑((s*k) !) : K)⁻¹ /
        (∏ i ∈ S, ∏ j ∈ Sᶜ, (y i - y j))
    lead = B * (reciprocalFactorial s k : Matrix _ _ K).det ∧ lead ≠ 0 := by
  have h := drifted_weighted_moment y hy g (s*k) le_rfl
  dsimp only
  rw [h]
  simp only [↓reduceIte]
  exact ⟨True.intro, mul_ne_zero hB (det_reciprocalFactorial_ne_zero s k)⟩

end ConfluentVandermonde

end
