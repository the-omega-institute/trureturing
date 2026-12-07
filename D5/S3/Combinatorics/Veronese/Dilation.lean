/- GID: D5/S3/Combinatorics/Veronese/Dilation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Veronese/Dilation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Polynomial dilation gives the characteristic polynomial of the full Veronese coefficient matrix. -/

import D5.S3.Combinatorics.Veronese.CoefficientMatrix
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Expand
import Mathlib.RingTheory.PowerSeries.WellKnown
import Mathlib.Tactic.Ring

/-!
# Dilation and the full Veronese coefficient matrix

The parameter `n` is `m - 1`. An index `i : Fin n` labels the positive
exponent `i.val + 1`. Coefficient identities use finite antidiagonal sums.
-/

open scoped BigOperators
open Polynomial Module

namespace D5.S3.Combinatorics.Veronese.Dilation

variable {K : Type*} [Field K] [CharZero K]

/-- The base-`b` digit polynomial. -/
private noncomputable def digitPolynomial (K : Type*) [Semiring K] (b : ℕ) : K[X] :=
  ∑ k ∈ Finset.range b, X ^ k

/-- The full coefficient matrix. Multiplication by the column monomial
implements the zero convention at negative coefficient indices. -/
private noncomputable def fullMatrix (K : Type*) [Semiring K] (b n : ℕ) :
    Matrix (Fin n) (Fin n) K :=
  fun i j => (X ^ (j.val + 1) * digitPolynomial K b ^ (n + 1)).coeff (b * (i.val + 1))

omit [CharZero K] in
private theorem fullMatrix_apply (b n : ℕ) (i j : Fin n) :
    fullMatrix K b n i j =
      if j.val + 1 ≤ b * (i.val + 1)
      then (digitPolynomial K b ^ (n + 1)).coeff (b * (i.val + 1) - (j.val + 1))
      else 0 := by
  unfold fullMatrix
  rw [mul_comm, coeff_mul_X_pow']

/-- The polynomial P_j, with j in the one-based convention of the formula. -/
private noncomputable def basisPolynomial (K : Type*) [Field K] (n j : ℕ) : K[X] :=
  (↑n.factorial : K)⁻¹ • (descPochhammer K n).comp (X + C ((n : K) - j))

private theorem basisPolynomial_eval (n j t : ℕ) (hj : j ≤ n) :
    (basisPolynomial K n j).eval (t : K) =
      if j ≤ t then (((n + (t - j)).choose n : ℕ) : K) else 0 := by
  simp only [basisPolynomial, eval_smul, eval_comp, eval_add, eval_X, eval_C, smul_eq_mul]
  split_ifs with h
  · have harg : (t : K) + ((n : K) - j) = ((n + (t - j) : ℕ) : K) := by
      rw [Nat.cast_add, Nat.cast_sub h]
      ring
    rw [harg, Nat.cast_choose_eq_descPochhammer_div, div_eq_mul_inv, mul_comm]
  · have hn : (t + n - j : ℕ) < n := by omega
    have harg : (t : K) + ((n : K) - j) = ((t + n - j : ℕ) : K) := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]
      ring
    rw [harg, descPochhammer_eval_coe_nat_of_lt hn, mul_zero]

private noncomputable def binomialSeries (K : Type*) [CommRing K] (n : ℕ) :
    PowerSeries K :=
  (PowerSeries.invOneSubPow K (n + 1)).val

private theorem basisPolynomial_eval_coeff (n j t : ℕ) (hj : j ≤ n) :
    (basisPolynomial K n j).eval (t : K) =
      (PowerSeries.X ^ j * binomialSeries K n).coeff t := by
  rw [basisPolynomial_eval n j t hj, PowerSeries.coeff_X_pow_mul']
  simp [binomialSeries, PowerSeries.invOneSubPow_val_succ_eq_mk_add_choose]

omit [CharZero K] in
/-- Sampling multiples of b commutes with convolution by a series expanded by b.
The reindexing is on the finite antidiagonal of the coefficient being read. -/
private theorem coeff_expand_mul_sample {b : ℕ} (hb : b ≠ 0)
    (A B : PowerSeries K) (t : ℕ) :
    (A.expand b hb * B).coeff (b * t) =
      ∑ u ∈ Finset.antidiagonal t, A.coeff u.1 * B.coeff (b * u.2) := by
  classical
  rw [PowerSeries.coeff_mul]
  let supported := (Finset.antidiagonal (b * t)).filter (fun v : ℕ × ℕ => b ∣ v.1)
  calc
    _ = ∑ v ∈ supported, (A.expand b hb).coeff v.1 * B.coeff v.2 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun v _ => ?_
      by_cases hv : b ∣ v.1
      · simp [hv]
      · simp [hv, PowerSeries.coeff_expand_of_not_dvd b hb A hv]
    _ = _ := by
      symm
      refine Finset.sum_bij (fun u _ => (b * u.1, b * u.2)) ?_ ?_ ?_ ?_
      · intro u hu
        have hu' := Finset.mem_antidiagonal.mp hu
        exact Finset.mem_filter.mpr ⟨Finset.mem_antidiagonal.mpr
          (by dsimp; rw [← Nat.mul_add, hu']), dvd_mul_right _ _⟩
      · intro u _ v _ huv
        exact Prod.ext (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hb) (congrArg Prod.fst huv))
          (Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hb) (congrArg Prod.snd huv))
      · rintro ⟨v, w⟩ hvw
        obtain ⟨hsum, hdiv⟩ := Finset.mem_filter.mp hvw
        obtain ⟨a, rfl⟩ := hdiv
        have hsum' : b * a + w = b * t := Finset.mem_antidiagonal.mp hsum
        have hat : a ≤ t := by
          apply (Nat.mul_le_mul_left_iff (Nat.pos_of_ne_zero hb)).mp
          omega
        have hw : w = b * (t - a) := by
          rw [Nat.mul_sub_left_distrib]
          omega
        exact ⟨(a, t - a), Finset.mem_antidiagonal.mpr (by dsimp; omega),
          Prod.ext rfl hw.symm⟩
      · intro u _
        rw [PowerSeries.coeff_expand_mul]

omit [CharZero K] in
private theorem digitPolynomial_natDegree_le (b : ℕ) :
    (digitPolynomial K b).natDegree ≤ b - 1 := by
  apply natDegree_sum_le_of_forall_le
  intro k hk
  exact (natDegree_X_pow_le k).trans (by simpa using Nat.le_pred_of_lt (Finset.mem_range.mp hk))

omit [CharZero K] in
private theorem window_natDegree_lt {b n j : ℕ} (hb : b ≠ 0) (hj : j ≤ n) :
    (X ^ j * digitPolynomial K b ^ (n + 1)).natDegree < b * (n + 1) := by
  calc
    _ ≤ (X ^ j : K[X]).natDegree + (digitPolynomial K b ^ (n + 1)).natDegree :=
      natDegree_mul_le
    _ ≤ n + (n + 1) * (b - 1) := Nat.add_le_add
      ((natDegree_X_pow_le j).trans hj)
      (natDegree_pow_le.trans (Nat.mul_le_mul_left _ (digitPolynomial_natDegree_le b)))
    _ < b * (n + 1) := by
      rw [Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_comm (n + 1) b]
      have := Nat.le_mul_of_pos_left (n + 1) (Nat.pos_of_ne_zero hb)
      omega

omit [CharZero K] in
private theorem window_generating {b : ℕ} (hb : b ≠ 0) (n j : ℕ) :
    (binomialSeries K n).expand b hb *
      (↑((X : K[X]) ^ j * digitPolynomial K b ^ (n + 1)) : PowerSeries K) =
        PowerSeries.X ^ j * binomialSeries K n := by
  let G : PowerSeries K := ↑(digitPolynomial K b)
  have hG : (1 - PowerSeries.X : PowerSeries K) * G = 1 - PowerSeries.X ^ b := by
    have heq : G = ∑ i ∈ Finset.range b, (PowerSeries.X : PowerSeries K) ^ i := by
      change Polynomial.coeToPowerSeries.ringHom (∑ i ∈ Finset.range b, (X : K[X]) ^ i) = _
      simp only [map_sum, map_pow, Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
    rw [heq, mul_neg_geom_sum]
  have hInv : (1 - PowerSeries.X : PowerSeries K) ^ (n + 1) * binomialSeries K n = 1 := by
    rw [← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
    exact (PowerSeries.invOneSubPow K (n + 1)).inv_val
  have hExp : (1 - PowerSeries.X ^ b : PowerSeries K) ^ (n + 1) *
      (binomialSeries K n).expand b hb = 1 := by
    simpa using congrArg (PowerSeries.expand b hb (R := K)) hInv
  have hCancel : IsUnit (1 - PowerSeries.X : PowerSeries K) := by
    rw [← pow_one (1 - PowerSeries.X : PowerSeries K),
      ← PowerSeries.invOneSubPow_inv_eq_one_sub_pow]
    exact ⟨(PowerSeries.invOneSubPow K 1)⁻¹, rfl⟩
  apply (hCancel.pow (n + 1)).mul_left_cancel
  rw [Polynomial.coe_mul, Polynomial.coe_pow, Polynomial.coe_X, Polynomial.coe_pow]
  change (1 - PowerSeries.X) ^ (n + 1) *
    ((binomialSeries K n).expand b hb * (PowerSeries.X ^ j * G ^ (n + 1))) = _
  calc
    _ = PowerSeries.X ^ j *
        (((1 - PowerSeries.X) * G) ^ (n + 1) * (binomialSeries K n).expand b hb) := by
      rw [mul_pow]
      ring
    _ = PowerSeries.X ^ j := by rw [hG, hExp, mul_one]
    _ = _ := by
      rw [mul_left_comm, hInv, mul_one]

omit [CharZero K] in
/-- The decimated numerator has exactly the indicated finite monomial expansion. -/
private theorem window_sample {b n : ℕ} (hb : b ≠ 0) (j : Fin n) (t : ℕ) :
    (X ^ (j.val + 1) * digitPolynomial K b ^ (n + 1)).coeff (b * t) =
      (∑ i : Fin n, PowerSeries.C (fullMatrix K b n i j) *
        PowerSeries.X ^ (i.val + 1)).coeff t := by
  classical
  simp only [map_sum, PowerSeries.coeff_C_mul_X_pow]
  by_cases ht : 1 ≤ t ∧ t ≤ n
  · let i : Fin n := ⟨t - 1, by omega⟩
    have hi : i.val + 1 = t := by dsimp [i]; omega
    rw [Finset.sum_eq_single i]
    · simp [← hi, fullMatrix]
    · intro k _ hki
      apply ite_eq_right
      intro h
      exact hki (Fin.ext (by omega))
    · simp
  · rw [Finset.sum_eq_zero]
    · rcases Nat.eq_zero_or_pos t with rfl | ht'
      · simp
      · have hnt : n + 1 ≤ t := by omega
        exact coeff_eq_zero_of_natDegree_lt
          ((window_natDegree_lt (K := K) hb (n := n)
            (j := j.val + 1) (by omega)).trans_le (Nat.mul_le_mul_left b hnt))
    · intro i _
      apply ite_eq_right
      omega

/-- Dilation of each explicit basis polynomial has column j of the full
coefficient matrix as its coordinates. -/
private theorem basisPolynomial_comp (b n : ℕ) (hb : b ≠ 0) (j : Fin n) :
    (basisPolynomial K n (j.val + 1)).comp (C (b : K) * X) =
      ∑ i : Fin n, fullMatrix K b n i j • basisPolynomial K n (i.val + 1) := by
  apply eq_of_infinite_eval_eq
  refine (Set.infinite_range_of_injective (Nat.cast_injective (R := K))).mono ?_
  rintro _ ⟨t, rfl⟩
  simp only [Set.mem_ofPred_eq, eval_comp, eval_mul, eval_C, eval_X, ← Nat.cast_mul,
    eval_finsetSum, eval_smul, smul_eq_mul]
  rw [basisPolynomial_eval_coeff _ _ _ (by omega)]
  simp_rw [basisPolynomial_eval_coeff n _ t (Nat.succ_le_of_lt (Fin.isLt _))]
  let B : PowerSeries K := ↑((X : K[X]) ^ (j.val + 1) * digitPolynomial K b ^ (n + 1))
  let A := binomialSeries K n
  calc
    _ = (A.expand b hb * B).coeff (b * t) := by rw [window_generating hb]
    _ = ∑ u ∈ Finset.antidiagonal t, A.coeff u.1 * B.coeff (b * u.2) :=
      coeff_expand_mul_sample hb A B t
    _ = (A * ∑ i : Fin n, PowerSeries.C (fullMatrix K b n i j) *
        PowerSeries.X ^ (i.val + 1)).coeff t := by
      rw [PowerSeries.coeff_mul]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Polynomial.coeff_coe, window_sample hb j u.2]
    _ = _ := by
      rw [Finset.mul_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_left_comm, PowerSeries.coeff_C_mul, mul_comm A]

/-- Polynomials of degree at most n whose constant coefficient is zero. -/
private noncomputable def dilationSpace (K : Type*) [Field K] (n : ℕ) : Submodule K K[X] :=
  degreeLE K n ⊓ LinearMap.ker (lcoeff K 0)

omit [CharZero K] in
private theorem mem_dilationSpace (n : ℕ) (p : K[X]) :
    p ∈ dilationSpace K n ↔ p.natDegree ≤ n ∧ p.eval 0 = 0 := by
  simp only [dilationSpace, Submodule.mem_inf, mem_degreeLE, LinearMap.mem_ker,
    lcoeff_apply, coeff_zero_eq_eval_zero, natDegree_le_iff_degree_le]

private noncomputable def monomialCoordinates (K : Type*) [Field K] (n : ℕ) :
    dilationSpace K n ≃ₗ[K] (Fin n → K) := by
  let coord : dilationSpace K n →ₗ[K] (Fin n → K) :=
    LinearMap.pi fun i => (lcoeff K (i.val + 1)).comp (dilationSpace K n).subtype
  apply LinearEquiv.ofBijective coord
  constructor
  · intro p q hpq
    apply Subtype.ext
    ext k
    have hpd := (mem_dilationSpace n p.val).mp p.property
    have hqd := (mem_dilationSpace n q.val).mp q.property
    by_cases hk : 1 ≤ k ∧ k ≤ n
    · let i : Fin n := ⟨k - 1, by omega⟩
      have hi : i.val + 1 = k := by dsimp [i]; omega
      exact hi ▸ congrFun hpq i
    · rcases Nat.eq_zero_or_pos k with rfl | hk'
      · simpa only [coeff_zero_eq_eval_zero] using hpd.2.trans hqd.2.symm
      · have hnk : n < k := by omega
        rw [coeff_eq_zero_of_natDegree_lt (hpd.1.trans_lt hnk),
          coeff_eq_zero_of_natDegree_lt (hqd.1.trans_lt hnk)]
  · intro a
    let p : K[X] := ∑ i : Fin n, C (a i) * X ^ (i.val + 1)
    have hp : p ∈ dilationSpace K n := by
      apply (mem_dilationSpace n p).mpr
      constructor
      · apply natDegree_sum_le_of_forall_le
        intro i _
        exact (natDegree_C_mul_X_pow_le _ _).trans (Nat.succ_le_of_lt i.isLt)
      · simp [p, eval_finsetSum]
    refine ⟨⟨p, hp⟩, funext fun i => ?_⟩
    change p.coeff (i.val + 1) = a i
    simp only [p, finsetSum_coeff, coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hki
      apply ite_eq_right
      intro h
      exact hki (Fin.ext (by omega))
    · simp

/-- The monomial basis X, …, X^n of the dilation space. -/
private noncomputable def monomialBasis (K : Type*) [Field K] (n : ℕ) :
    Basis (Fin n) K (dilationSpace K n) :=
  Basis.ofEquivFun (monomialCoordinates K n)

omit [CharZero K] in
private theorem monomialBasis_apply (n : ℕ) (j : Fin n) :
    ((monomialBasis K n j : dilationSpace K n) : K[X]) = X ^ (j.val + 1) := by
  have hcoeff (i : Fin n) :
      (↑(monomialBasis K n j) : K[X]).coeff (i.val + 1) = if j = i then 1 else 0 := by
    change monomialCoordinates K n (monomialBasis K n j) i = _
    rw [← Basis.ofEquivFun_repr_apply]
    change (monomialBasis K n).repr (monomialBasis K n j) i = _
    simp only [Basis.repr_self, Finsupp.single_apply]
  ext k
  rw [coeff_X_pow]
  by_cases hkn : 1 ≤ k ∧ k ≤ n
  · let i : Fin n := ⟨k - 1, by omega⟩
    have hi : i.val + 1 = k := by dsimp [i]; omega
    calc
      _ = (↑(monomialBasis K n j) : K[X]).coeff (i.val + 1) := by rw [hi]
      _ = if j = i then 1 else 0 := hcoeff i
      _ = _ := by
        rw [← hi]
        have heq : (j = i) = (i.val + 1 = j.val + 1) := propext
          ⟨fun h => by rw [h], fun h => Fin.ext (by omega)⟩
        simp [heq]
  · rw [ite_eq_right (by omega)]
    have hp := (mem_dilationSpace n (↑(monomialBasis K n j) : K[X])).mp
      (monomialBasis K n j).property
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simpa only [coeff_zero_eq_eval_zero] using hp.2
    · exact coeff_eq_zero_of_natDegree_lt (by omega)

private noncomputable def explicitBasisVector (K : Type*) [Field K] [CharZero K]
    (n : ℕ) (j : Fin n) : dilationSpace K n :=
  ⟨basisPolynomial K n (j.val + 1), (mem_dilationSpace n _).mpr ⟨by
    apply (natDegree_smul_le _ _).trans
    apply natDegree_comp_le.trans
    rw [descPochhammer_natDegree, natDegree_X_add_C, mul_one], by
    rw [← Nat.cast_zero, basisPolynomial_eval _ _ _ (Nat.succ_le_of_lt j.isLt)]
    simp⟩⟩

private theorem explicitBasisVector_independent (n : ℕ) :
    LinearIndependent K (explicitBasisVector K n) := by
  let E : Matrix (Fin n) (Fin n) K := fun i j =>
    (basisPolynomial K n (j.val + 1)).eval ((i.val + 1 : ℕ) : K)
  have hE (i j : Fin n) :
      E i j = if j.val ≤ i.val then (((n + (i.val - j.val)).choose n : ℕ) : K) else 0 := by
    simpa [E] using basisPolynomial_eval (K := K) n (j.val + 1) (i.val + 1)
      (Nat.succ_le_of_lt j.isLt)
  have hLower : E.IsLowerTriangular := by
    intro i j hij
    have hji : i.val < j.val := hij
    rw [hE, ite_eq_right (not_le_of_gt hji)]
  have hUnit : IsUnit E := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hLower.det_ne_zero_iff]
    intro i
    simp [Matrix.diag, hE]
  rw [Fintype.linearIndependent_iff]
  intro a ha i
  have he : E.mulVec a = E.mulVec 0 := by
    ext j
    have h := congrArg (fun p : dilationSpace K n => p.val.eval ((j.val + 1 : ℕ) : K)) ha
    simpa [Matrix.mulVec, dotProduct, E, explicitBasisVector, eval_finsetSum, eval_smul,
      mul_comm] using h
  exact congrFun (Matrix.mulVec_injective_iff_isUnit.mpr hUnit he) i

/-- The explicit basis P_1, …, P_n. -/
private noncomputable def explicitBasis (K : Type*) [Field K] [CharZero K] (n : ℕ) :
    Basis (Fin n) K (dilationSpace K n) := by
  letI := Module.Finite.of_basis (monomialBasis K n)
  exact basisOfLinearIndependentOfCardEqFinrank' (explicitBasisVector K n)
    (explicitBasisVector_independent n) (Module.finrank_eq_card_basis (monomialBasis K n)).symm

private theorem explicitBasis_apply (n : ℕ) (j : Fin n) :
    (↑(explicitBasis K n j) : K[X]) = basisPolynomial K n (j.val + 1) := by
  simp [explicitBasis, explicitBasisVector]

/-- Dilation sends P(X) to P(bX). -/
private noncomputable def dilation (K : Type*) [Field K] (b n : ℕ) :
    dilationSpace K n →ₗ[K] dilationSpace K n where
  toFun p := ⟨p.val.comp (C (b : K) * X), by
    obtain ⟨hdeg, hzero⟩ := (mem_dilationSpace n p.val).mp p.property
    apply (mem_dilationSpace n _).mpr
    refine ⟨natDegree_comp_le.trans ?_, by simpa [eval_comp] using hzero⟩
    simpa [Nat.mul_one] using Nat.mul_le_mul hdeg (natDegree_C_mul_X_pow_le (b : K) 1)⟩
  map_add' p q := by apply Subtype.ext; exact add_comp
  map_smul' a p := by
    apply Subtype.ext
    exact Polynomial.smul_comp a p.val (C (b : K) * X)

omit [CharZero K] in
private theorem dilation_apply (b n : ℕ) (p : dilationSpace K n) :
    (↑(dilation K b n p) : K[X]) = p.val.comp (C (b : K) * X) := rfl

private theorem fullMatrix_eq_toMatrix (b n : ℕ) (hb : b ≠ 0) :
    fullMatrix K b n = LinearMap.toMatrix (explicitBasis K n) (explicitBasis K n)
      (dilation K b n) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  have h : dilation K b n (explicitBasis K n j) =
      ∑ k : Fin n, fullMatrix K b n k j • explicitBasis K n k := by
    apply Subtype.ext
    simpa only [dilation_apply, explicitBasis_apply, Submodule.coe_sum,
      Submodule.coe_smul] using basisPolynomial_comp (K := K) b n hb j
  rw [h, Basis.repr_sum_self]

omit [CharZero K] in
private theorem dilation_toMatrix_monomialBasis (b n : ℕ) :
    LinearMap.toMatrix (monomialBasis K n) (monomialBasis K n) (dilation K b n) =
      Matrix.diagonal (fun i : Fin n => (b : K) ^ (i.val + 1)) := by
  ext i j
  rw [LinearMap.toMatrix_apply]
  have h : dilation K b n (monomialBasis K n j) =
      (b : K) ^ (j.val + 1) • monomialBasis K n j := by
    apply Subtype.ext
    simp only [dilation_apply, monomialBasis_apply, Submodule.coe_smul, pow_comp, X_comp,
      C_mul', smul_pow]
  rw [h]
  by_cases hij : i = j
  · subst j
    simp
  · simp [hij]

private theorem fullMatrix_charpoly (b n : ℕ) (hb : b ≠ 0) :
    (fullMatrix K b n).charpoly = ∏ i : Fin n, (X - C ((b : K) ^ (i.val + 1))) := by
  let := Module.Finite.of_basis (monomialBasis K n)
  let := Module.Free.of_basis (monomialBasis K n)
  rw [fullMatrix_eq_toMatrix b n hb, LinearMap.charpoly_toMatrix,
    ← LinearMap.charpoly_toMatrix (dilation K b n) (monomialBasis K n), dilation_toMatrix_monomialBasis,
    Matrix.charpoly_diagonal]

private theorem fullMatrix_det (b n : ℕ) (hb : b ≠ 0) :
    (fullMatrix K b n).det = ∏ i : Fin n, (b : K) ^ (i.val + 1) := by
  rw [fullMatrix_eq_toMatrix b n hb, LinearMap.det_toMatrix_eq_det_toMatrix
    (explicitBasis K n) (monomialBasis K n), dilation_toMatrix_monomialBasis, Matrix.det_diagonal]


private theorem digitPolynomial_map (b : ℕ) :
    (Veronese.digitPolynomial b).map (Nat.castRingHom ℝ) = digitPolynomial ℝ b := by
  unfold Veronese.digitPolynomial digitPolynomial
  change (Polynomial.mapRingHom (Nat.castRingHom ℝ)) (∑ k ∈ Finset.range b, X ^ k) = _
  rw [map_sum]
  exact Finset.sum_congr rfl fun k _ => by
    change ((X ^ k : ℕ[X]).map (Nat.castRingHom ℝ)) = X ^ k
    rw [Polynomial.map_pow, Polynomial.map_X]

private theorem fullMatrix_real_eq (b n : ℕ) :
    fullMatrix ℝ b n = determiningMatrix b (n + 1) 0 := by
  ext i j
  rw [fullMatrix_apply]
  simp only [determiningMatrix, Matrix.of_apply, Nat.cast_zero, zero_add]
  let a := b * (i.val + 1)
  let c := j.val + 1
  have he : (b : ℤ) * ((i.val : ℤ) + 1) - ((j.val : ℤ) + 1) =
      (a : ℤ) - (c : ℤ) := by simp [a, c]
  rw [he, digitCoefficient]
  change (if c ≤ a then (digitPolynomial ℝ b ^ (n + 1)).coeff (a - c) else 0) = _
  by_cases h : c ≤ a
  · have hs : 0 ≤ (a : ℤ) - (c : ℤ) := by omega
    have hi : ((a : ℤ) - (c : ℤ)).toNat = a - c := by omega
    rw [ite_eq_left h, ite_eq_left hs, hi, ← digitPolynomial_map, ← Polynomial.map_pow,
      Polynomial.coeff_map]
    rfl
  · have hs : ¬ 0 ≤ (a : ℤ) - (c : ℤ) := by omega
    rw [ite_eq_right h, ite_eq_right hs, Nat.cast_zero]

/-- The full coefficient matrix has characteristic roots given by the positive powers of
the base with exponents from one to its size. -/
theorem determiningMatrix_zero_charpoly (b n : ℕ) (hb : 1 ≤ b) :
    (determiningMatrix b (n + 1) 0).charpoly =
      ∏ i : Fin n, (X - C ((b : ℝ) ^ (i.val + 1))) := by
  rw [← fullMatrix_real_eq]
  exact fullMatrix_charpoly b n (by omega)

/-- The determinant of the full coefficient matrix is the product of the dilation factors. -/
theorem determiningMatrix_zero_det (b n : ℕ) (hb : 1 ≤ b) :
    (determiningMatrix b (n + 1) 0).det = ∏ i : Fin n, (b : ℝ) ^ (i.val + 1) := by
  rw [← fullMatrix_real_eq]
  exact fullMatrix_det b n (by omega)

end D5.S3.Combinatorics.Veronese.Dilation
