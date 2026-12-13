/- GID: D5/S3/Quantum/QuantumChannels/CyclicPauli/CyclicNegativeQubitPositivity
   generality: I
   mirror-B: D5/B/S3/Quantum/QuantumChannels/CyclicPauli/CyclicNegativeQubitPositivity
   mirror-E: none(waiver:kernel-checked-inner-product-proof)
   anchors: []
   utility: none
   digest: An adjoint-range estimate and a circular witness give the sharp negative qubit cutoff of the cyclic Pauli map. -/

import D5.S3.Quantum.QuantumChannels.CyclicPauli.CyclicQubitPositivity
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.FieldSimp

open Matrix
open scoped BigOperators ComplexOrder Matrix.Norms.Frobenius

set_option autoImplicit false

namespace D5.S3.Quantum.QuantumChannels.CyclicPauli

/-- Magnitude of half the least sector pairing on unit rank-two tests. -/
noncomputable def negativeSlope : ℝ := (3 + Real.sqrt 13) / 4

private theorem one_lt_negativeSlope : 1 < negativeSlope := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)
  have hn := Real.sqrt_nonneg (13 : ℝ)
  unfold negativeSlope
  by_contra! hc
  have hb : Real.sqrt 13 ≤ 1 := by linarith
  nlinarith [mul_nonneg hn (sub_nonneg.mpr hb)]

private theorem negativeSlope_sq : negativeSlope ^ 2 = 3 / 2 * negativeSlope + 1 / 4 := by
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)
  unfold negativeSlope
  nlinarith

private theorem negativeSlope_eq : negativeSlope = 3 / 2 + 1 / (4 * negativeSlope) := by
  have hp : 0 < negativeSlope := lt_trans (by norm_num) one_lt_negativeSlope
  have hd : negativeSlope - 3 / 2 = 1 / (4 * negativeSlope) :=
    (eq_div_iff (ne_of_gt (mul_pos (by norm_num) hp))).2 (by nlinarith [negativeSlope_sq])
  linarith

private theorem weighted_pair (a d c q : ℝ) (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hq : 0 < q) (hc : c ^ 2 ≤ a * d) :
    c ≤ q * d + a / (4 * q) := by
  let left := q * d
  let right := a / (4 * q)
  have hLeft : 0 ≤ left := mul_nonneg hq.le hd
  have hRight : 0 ≤ right := div_nonneg ha (mul_nonneg (by norm_num) hq.le)
  have cross : 4 * left * right = a * d := by
    dsimp [left, right]
    field_simp
  change c ≤ left + right
  by_contra! h
  have hc' : 0 < c + (left + right) := by linarith
  have hsq := mul_pos (sub_pos.mpr h) hc'
  nlinarith [sq_nonneg (left - right)]

private theorem negativeSupportBound (τ a d c n m : ℝ) (ht₀ : 0 ≤ τ) (ht₁ : τ ≤ 1)
    (hn : 0 ≤ n) (ha : 0 ≤ a) (hd : 0 ≤ d) (hSupport : a ≤ τ * n)
    (hTrace : d ≤ (2 - τ) * m) (hPair : c ^ 2 ≤ a * d) :
    3 / 2 * a + c - d / 2 + (2 - τ) * m / 2 ≤ negativeSlope * (n + m) := by
  let k := 2 - τ
  have hk₀ : 0 < k := by dsimp [k]; linarith
  have hk₁ : k ≤ 2 := by dsimp [k]; linarith
  have hSlope := one_lt_negativeSlope
  have hSlopePos : 0 < negativeSlope := lt_trans (by norm_num) hSlope
  let q := negativeSlope / k
  have hq : 0 < q := div_pos hSlopePos hk₀
  have hcross := weighted_pair a d c q ha hd hq hPair
  have hqmul : q * k = negativeSlope := div_mul_cancel₀ _ hk₀.ne'
  have hqhalf : 0 ≤ q - 1 / 2 := by
    have hkabs : k / 2 ≤ negativeSlope := by linarith
    have hDiv : 1 / 2 ≤ q := (le_div_iff₀ hk₀).2 (by linarith)
    linarith
  have hRestore : c - d / 2 + k * m / 2 ≤ negativeSlope * m + a / (4 * q) := by
    have hprod := mul_nonneg hqhalf (sub_nonneg.mpr (show d ≤ k * m from hTrace))
    nlinarith [congrArg (fun x : ℝ => x * m) hqmul]
  have hInv : 1 / (4 * q) = k / (4 * negativeSlope) := by
    dsimp [q]
    field_simp
  have hCoef : 0 ≤ 3 / 2 + 1 / (4 * q) := by positivity
  have hSlack : 0 ≤ negativeSlope - τ * (3 / 2 + 1 / (4 * q)) := by
    rw [hInv]
    have heq : negativeSlope - τ * (3 / 2 + k / (4 * negativeSlope)) =
        (1 - τ) * (3 / 2 + (1 - τ) / (4 * negativeSlope)) := by
      calc
        _ = (3 / 2 + 1 / (4 * negativeSlope)) -
              τ * (3 / 2 + k / (4 * negativeSlope)) := by nth_rw 1 [negativeSlope_eq]
        _ = _ := by dsimp [k]; ring
    rw [heq]
    exact mul_nonneg (sub_nonneg.mpr ht₁) (by positivity)
  have hnCap : (3 / 2 + 1 / (4 * q)) * a ≤ negativeSlope * n := by
    have hb := mul_nonneg hCoef (sub_nonneg.mpr hSupport)
    have ht := mul_nonneg hSlack hn
    nlinarith
  change 3 / 2 * a + c - d / 2 + k * m / 2 ≤ negativeSlope * (n + m)
  calc
    _ ≤ (3 / 2 + 1 / (4 * q)) * a + negativeSlope * m := by
      rw [add_mul, one_div_mul_eq_div]
      linarith [hRestore]
    _ ≤ negativeSlope * (n + m) := by rw [mul_add]; exact add_le_add hnCap (le_refl _)

private def tripletTrace (A : Matrix Site Site ℂ) : ℂ :=
  A 1 1 + A 2 2 + A 3 3

private def mixedSymmetricSq (A : Matrix Site Site ℂ) : ℝ :=
  Complex.normSq (A 0 1 + A 1 0) + Complex.normSq (A 0 2 + A 2 0) +
    Complex.normSq (A 0 3 + A 3 0)

private theorem negative_sector_pairing (A : Matrix Site Site ℂ) :
    -(pairing sector2 A).re / 2 =
       (3/2) * Complex.normSq (A 0 0) +
       (star (A 0 0) * tripletTrace A).re - Complex.normSq (tripletTrace A) / 2 -
       mixedSymmetricSq A / 2 + tripletSkewSq A / 2 := by
  have h := sector_square_completion 0 A
  simp only [zero_mul, zero_sub] at h
  rw [show -(pairing sector2 A).re / 2 = -((pairing sector2 A).re / 2) by ring, h]
  norm_num [weightedFrobSq, mixedSq, mixedSkewSq, mixedSymmetricSq, signedTrace,
    tripletTrace, Complex.normSq_apply, Complex.mul_re]
  ring
/-- The negative pairing is bounded by the numerical support estimates. -/
private theorem negative_sector_upper_of_support (A : Matrix Site Site ℂ) (τ n m : ℝ)
    (ht₀ : 0 ≤ τ) (ht₁ : τ ≤ 1) (hn : 0 ≤ n)
    (hnorm : frobSq A = n + m)
    (hSinglet : Complex.normSq (A 0 0) ≤ τ * n)
    (hTrace : Complex.normSq (tripletTrace A) ≤ (2 - τ) * m)
    (hSkew : tripletSkewSq A ≤ (2 - τ) * m) :
    -(pairing sector2 A).re / 2 ≤ negativeSlope * frobSq A := by
  let a := Complex.normSq (A 0 0)
  let d := Complex.normSq (tripletTrace A)
  let z := star (A 0 0) * tripletTrace A
  have ha : 0 ≤ a := Complex.normSq_nonneg _
  have hd : 0 ≤ d := Complex.normSq_nonneg _
  have hz : z.re ^ 2 ≤ a * d := by
    have hzd : Complex.normSq z = a * d := by
      dsimp [z, a, d]
      rw [Complex.normSq_mul]
      simp
    rw [← hzd, Complex.normSq_apply]
    nlinarith [sq_nonneg z.im]
  have hmixed : 0 ≤ mixedSymmetricSq A := by
    unfold mixedSymmetricSq
    exact add_nonneg (add_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _))
      (Complex.normSq_nonneg _)
  rw [hnorm, negative_sector_pairing]
  calc
    _ ≤ 3 / 2 * a + z.re - d / 2 + (2 - τ) * m / 2 := by
      dsimp [a, d, z]
      linarith
    _ ≤ negativeSlope * (n + m) :=
      negativeSupportBound τ a d z.re n m ht₀ ht₁ hn ha hd hSinglet hTrace hz

section SupportEstimates

variable {m n k : Type*}

/-- The complex-linear skew part in the given coordinates. -/
private noncomputable def skew (A : Matrix n n ℂ) : Matrix n n ℂ :=
  (2 : ℂ)⁻¹ • (A - Aᵀ)

/-- The dyad with entries `p i * conj (h j)`. -/
private def dyad (p h : n → ℂ) : Matrix n n ℂ :=
  vecMulVec p (star h)

private theorem frobenius_sq_eq_sum_normSq [Fintype m] [Fintype n] (A : Matrix m n ℂ) :
    ‖A‖ ^ 2 = ∑ i, ∑ j, Complex.normSq (A i j) := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp_rw [Real.rpow_two, Complex.sq_norm]
  exact Real.sq_sqrt (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (A i j))

private theorem norm_sq_skew_dyad [Fintype n] (p h : n → ℂ) :
    ‖skew (dyad p h)‖ ^ 2 =
      ((∑ i, Complex.normSq (p i)) * (∑ i, Complex.normSq (h i)) -
        Complex.normSq (∑ i, p i * h i)) / 2 := by
  classical
  simp only [skew, dyad, norm_smul, norm_inv, mul_pow, inv_pow,
    frobenius_sq_eq_sum_normSq, Matrix.sub_apply, Matrix.transpose_apply, vecMulVec_apply,
    Pi.star_apply, Complex.star_def, Complex.normSq_sub, Complex.normSq_mul, Complex.normSq_conj]
  have hcross (i j : n) :
      p i * (starRingEnd ℂ) (h j) * (starRingEnd ℂ) (p j * (starRingEnd ℂ) (h i)) =
        (p i * h i) * (starRingEnd ℂ) (p j * h j) := by
    simp only [map_mul, Complex.conj_conj]
    ring
  simp_rw [hcross, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hfirst :
      (∑ i, Complex.normSq (p i) * ∑ j, Complex.normSq (h j)) =
        (∑ i, Complex.normSq (p i)) * (∑ j, Complex.normSq (h j)) :=
    (Finset.sum_mul ..).symm
  have hsecond :
      (∑ i, ∑ j, Complex.normSq (p j) * Complex.normSq (h i)) =
        (∑ i, Complex.normSq (p i)) * (∑ j, Complex.normSq (h j)) := by
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum]
    exact hfirst
  have hsum :
      (∑ i, ∑ j, ((p i * h i) * (starRingEnd ℂ) (p j * h j)).re) =
        Complex.normSq (∑ i, p i * h i) := by
    rw [← Complex.ofReal_re (Complex.normSq (∑ i, p i * h i)), ← Complex.mul_conj,
      map_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Complex.re_sum]
  rw [hfirst, hsecond, hsum]
  have htwo : ‖(2 : ℂ)‖ = 2 := by exact_mod_cast Complex.norm_real (2 : ℝ)
  rw [htwo]
  ring

private theorem norm_sq_skew_dyad_le [Fintype n] (p h : n → ℂ) :
    ‖skew (dyad p h)‖ ^ 2 ≤
      (∑ i, Complex.normSq (p i)) * (∑ i, Complex.normSq (h i)) / 2 := by
  rw [norm_sq_skew_dyad]
  linarith [Complex.normSq_nonneg (∑ i, p i * h i)]

private theorem skew_mul_conjTranspose [Fintype k] (B R : Matrix n k ℂ) :
    skew (B * Rᴴ) = ∑ a, skew (dyad (fun i => B i a) (fun i => R i a)) := by
  ext i j
  simp [skew, dyad, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
    vecMulVec_apply, ← Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- A columnwise bound for the skew part of a product of right-support factors. -/
private theorem norm_sq_skew_mul_conjTranspose_le [Fintype n] [Fintype k] (B R : Matrix n k ℂ) :
    ‖skew (B * Rᴴ)‖ ^ 2 ≤ ‖B‖ ^ 2 * ‖R‖ ^ 2 / 2 := by
  classical
  let b (a : k) := ∑ i, Complex.normSq (B i a)
  let r (a : k) := ∑ i, Complex.normSq (R i a)
  let s (a : k) := ‖skew (dyad (fun i => B i a) (fun i => R i a))‖
  have hs (a : k) : s a ^ 2 ≤ b a * (r a / 2) := by
    simpa only [s, b, r, mul_div_assoc] using
      norm_sq_skew_dyad_le (fun i => B i a) (fun i => R i a)
  have hb (a : k) : 0 ≤ b a := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (B i a)
  have hr (a : k) : 0 ≤ r a := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (R i a)
  calc
    ‖skew (B * Rᴴ)‖ ^ 2 ≤ (∑ a, s a) ^ 2 := by
      rw [skew_mul_conjTranspose]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ (∑ a, b a) * ∑ a, r a / 2 :=
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun a _ => hb a)
        (fun a _ => div_nonneg (hr a) (by norm_num)) (fun a _ => hs a)
    _ = ‖B‖ ^ 2 * ‖R‖ ^ 2 / 2 := by
      rw [frobenius_sq_eq_sum_normSq, frobenius_sq_eq_sum_normSq, ← Finset.sum_div, mul_div_assoc]
      congr 2 <;> exact Finset.sum_comm

/-- The triplet rows in the ordered singlet–triplet coordinates. -/
private def tripletRows (X : Matrix (Fin 4) k ℂ) : Matrix (Fin 3) k ℂ :=
  X.submatrix Fin.succ id

/-- The squared overlap of the singlet with an orthonormal right-support frame. -/
private def singletOverlap [Fintype k] (Y : Matrix (Fin 4) k ℂ) : ℝ :=
  ∑ a, Complex.normSq (Y 0 a)

private theorem frobenius_sq_tripletRows [Fintype k] [DecidableEq k] (Y : Matrix (Fin 4) k ℂ)
    (hY : Yᴴ * Y = 1) :
    ‖tripletRows Y‖ ^ 2 = Fintype.card k - singletOverlap Y := by
  have hcol (a : k) : ∑ i, Complex.normSq (Y i a) = 1 := by
    have h := congrArg (fun M : Matrix k k ℂ => M a a) hY
    have hentry (z : ℂ) : star z * z = (Complex.normSq z : ℂ) :=
      (mul_comm _ _).trans (Complex.mul_conj z)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, hentry,
      Matrix.one_apply_eq] at h
    exact_mod_cast h
  have htotal : (∑ i, ∑ a, Complex.normSq (Y i a)) = (Fintype.card k : ℝ) := by
    rw [Finset.sum_comm]
    simp [hcol]
  rw [Fin.sum_univ_succ] at htotal
  rw [frobenius_sq_eq_sum_normSq]
  exact eq_sub_of_add_eq' htotal

private theorem norm_sq_skew_tripletBlock_le_card [Fintype k] [DecidableEq k]
    (A : Matrix (Fin 4) (Fin 4) ℂ)
    (X Y : Matrix (Fin 4) k ℂ) (hA : A = X * Yᴴ) (hY : Yᴴ * Y = 1) :
    ‖skew (A.submatrix Fin.succ Fin.succ)‖ ^ 2 ≤
      (Fintype.card k - singletOverlap Y) * ‖tripletRows X‖ ^ 2 / 2 := by
  have hD : A.submatrix Fin.succ Fin.succ = tripletRows X * (tripletRows Y)ᴴ := by
    ext i j
    simp [hA, tripletRows, Matrix.mul_apply, Matrix.conjTranspose_apply]
  rw [hD]
  calc
    _ ≤ ‖tripletRows X‖ ^ 2 * ‖tripletRows Y‖ ^ 2 / 2 :=
      norm_sq_skew_mul_conjTranspose_le _ _
    _ = _ := by
      rw [frobenius_sq_tripletRows Y hY]
      ring

/-- The three entry differences in the Chapter 39 triplet skew term. -/
private theorem norm_sq_skew_fin_three (D : Matrix (Fin 3) (Fin 3) ℂ) :
    ‖skew D‖ ^ 2 =
      (Complex.normSq (D 0 1 - D 1 0) + Complex.normSq (D 0 2 - D 2 0) +
        Complex.normSq (D 1 2 - D 2 1)) / 2 := by
  have htwo : ‖(2 : ℂ)‖ = 2 := by exact_mod_cast Complex.norm_real (2 : ℝ)
  rw [skew, norm_smul, mul_pow, norm_inv, htwo, frobenius_sq_eq_sum_normSq]
  simp [Fin.sum_univ_three, Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
  ring

/-- Express the triplet skew Frobenius norm in the chapter's full-matrix coordinates. -/
private theorem norm_sq_skew_tripletBlock (A : Matrix (Fin 4) (Fin 4) ℂ) :
    ‖skew (A.submatrix Fin.succ Fin.succ)‖ ^ 2 =
      (Complex.normSq (A 1 2 - A 2 1) + Complex.normSq (A 1 3 - A 3 1) +
        Complex.normSq (A 2 3 - A 3 2)) / 2 :=
  norm_sq_skew_fin_three (A.submatrix Fin.succ Fin.succ)

/-- Use an orthonormal basis of the adjoint range for the right factor. -/
private theorem exists_rightSupport_factorization [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) :
    ∃ r : ℕ, r = A.rank ∧ ∃ X Y : Matrix n (Fin r) ℂ, A = X * Yᴴ ∧ Yᴴ * Y = 1 := by
  let f := Aᴴ.toEuclideanLin
  let E := LinearMap.range f
  let b := EuclideanSpace.basisFun n ℂ
  let c := stdOrthonormalBasis ℂ E
  let Y := LinearMap.toMatrix c.toBasis b.toBasis E.subtype
  let Z := LinearMap.toMatrix b.toBasis c.toBasis f.rangeRestrict
  have hr : Module.finrank ℂ E = A.rank := by
    rw [← Matrix.rank_conjTranspose A]
    exact (Matrix.rank_eq_finrank_range_toLin Aᴴ b.toBasis b.toBasis).symm
  have hY : Yᴴ * Y = 1 := by
    let v (i : Fin (Module.finrank ℂ E)) : EuclideanSpace ℂ n := (c i : E)
    have hv : Orthonormal ℂ v := c.orthonormal.comp_linearIsometry E.subtypeₗᵢ
    have hentries : Y = of (fun i j => b.repr (v j) i) := by
      ext i j
      change LinearMap.toMatrix c.toBasis b.toBasis E.subtype i j = _
      rw [LinearMap.toMatrix_apply]
      rfl
    rw [hentries, ← Matrix.gram_eq_conjTranspose_mul b v]
    exact Matrix.gram_eq_one_iff_orthonormal.mpr hv
  have hA : Aᴴ = Y * Z := by
    change Aᴴ = LinearMap.toMatrix c.toBasis b.toBasis E.subtype *
      LinearMap.toMatrix b.toBasis c.toBasis f.rangeRestrict
    rw [← LinearMap.toMatrix_comp]
    change Aᴴ = LinearMap.toMatrix b.toBasis b.toBasis (Matrix.toLin b.toBasis b.toBasis Aᴴ)
    rw [LinearMap.toMatrix_toLin]
  refine ⟨_, hr, Zᴴ, Y, ?_, hY⟩
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using
    congrArg Matrix.conjTranspose hA

/-- Every matrix of rank at most two has the required factorization and skew bound. -/
private theorem exists_rightSupport_skew_bound (A : Matrix (Fin 4) (Fin 4) ℂ)
    (hr : A.rank ≤ 2) :
    ∃ r : ℕ, r = A.rank ∧ ∃ X Y : Matrix (Fin 4) (Fin r) ℂ,
      A = X * Yᴴ ∧ Yᴴ * Y = 1 ∧
      ‖skew (A.submatrix Fin.succ Fin.succ)‖ ^ 2 ≤
        (2 - singletOverlap Y) * ‖tripletRows X‖ ^ 2 / 2 := by
  obtain ⟨r, hRank, X, Y, hA, hY⟩ := exists_rightSupport_factorization A
  refine ⟨r, hRank, X, Y, hA, hY, (norm_sq_skew_tripletBlock_le_card A X Y hA hY).trans ?_⟩
  have hr' : (r : ℝ) ≤ 2 := by exact_mod_cast hRank.le.trans hr
  rw [Fintype.card_fin]
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_right hr' _) (sq_nonneg _)) (by norm_num)

end SupportEstimates

private theorem factor_row_energy {r : ℕ} (A : Matrix Site Site ℂ)
    (X Y : Matrix Site (Fin r) ℂ) (hA : A = X * Yᴴ) (hY : Yᴴ * Y = 1)
    (i : Site) : (∑ j, Complex.normSq (A i j)) = ∑ a, Complex.normSq (X i a) := by
  have h : A * Aᴴ = X * Xᴴ := by rw [hA, conjTranspose_mul, conjTranspose_conjTranspose,
    Matrix.mul_assoc, ← Matrix.mul_assoc Yᴴ Y Xᴴ, hY, Matrix.one_mul]
  have he := congrArg (fun B : Matrix Site Site ℂ => (B i i).re) h
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
    Complex.mul_conj, Complex.re_sum, Complex.ofReal_re] using he

private theorem overlap_le_one {r : ℕ} (Y : Matrix Site (Fin r) ℂ) (hY : Yᴴ * Y = 1) :
    singletOverlap Y ≤ 1 := by
  let P := Y * Yᴴ
  have hP : Pᴴ = P := by simp [P, Matrix.conjTranspose_mul]
  have hi : P * P = P := by
    dsimp [P]
    rw [Matrix.mul_assoc, ← Matrix.mul_assoc Yᴴ Y Yᴴ, hY, Matrix.one_mul]
  have h0 : P 0 0 = ((singletOverlap Y : ℝ) : ℂ) := by
    simp only [P, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.star_def,
      Complex.mul_conj, singletOverlap]
    exact (Complex.ofReal_sum _ _).symm
  have hcol : (∑ j, Complex.normSq (P j 0)) = singletOverlap Y := by
    have hs : Pᴴ * P = P := by rw [hP, hi]
    have he := congrArg (fun M : Matrix Site Site ℂ => (M 0 0).re) hs
    have hh (z : ℂ) : star z * z = (Complex.normSq z : ℂ) :=
      (mul_comm _ _).trans (Complex.mul_conj z)
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, hh,
      h0, Complex.re_sum, Complex.ofReal_re] using he
  have hterm : Complex.normSq (P 0 0) ≤ ∑ j, Complex.normSq (P j 0) :=
    Finset.single_le_sum (fun j _ => Complex.normSq_nonneg (P j 0)) (Finset.mem_univ 0)
  rw [h0, hcol] at hterm
  simp [Complex.normSq_apply] at hterm
  nlinarith

private theorem coefficient_pair {ι : Type*} [Fintype ι] (f g : ι → ℂ) :
    Complex.normSq (∑ i, f i * star (g i)) ≤
      (∑ i, Complex.normSq (f i)) * ∑ i, Complex.normSq (g i) := by
  simp only [Complex.normSq_eq_norm_sq]
  calc
    _ ≤ (∑ i, ‖f i * star (g i)‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by
      simp only [norm_mul, norm_star]
      exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖f i‖) (fun i => ‖g i‖)

private theorem negative_sector_rank_two_bound {A : Matrix Site Site ℂ} (hr : A.rank ≤ 2) :
    -(pairing sector2 A).re / 2 ≤ negativeSlope * frobSq A := by
  obtain ⟨r, hRank, X, Y, hA, hY, hSkew⟩ := exists_rightSupport_skew_bound A hr
  let τ := singletOverlap Y
  let n := ∑ a, Complex.normSq (X 0 a)
  let m := ‖tripletRows X‖ ^ 2
  have hτ₀ : 0 ≤ τ := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (Y 0 i)
  have hτ₁ : τ ≤ 1 := overlap_le_one Y hY
  have hn : 0 ≤ n := Finset.sum_nonneg fun i _ => Complex.normSq_nonneg (X 0 i)
  have hm : 0 ≤ m := sq_nonneg _
  have hnorm : frobSq A = n + m := by
    unfold frobSq
    simp only [factor_row_energy A X Y hA hY]
    rw [Fin.sum_univ_succ]
    congr 1
    change (∑ i, ∑ a, Complex.normSq (tripletRows X i a)) = ‖tripletRows X‖ ^ 2
    exact (frobenius_sq_eq_sum_normSq (tripletRows X)).symm
  have hSinglet : Complex.normSq (A 0 0) ≤ τ * n := by
    rw [hA, Matrix.mul_apply, mul_comm]
    simpa only [Matrix.conjTranspose_apply, n, τ, singletOverlap] using coefficient_pair (X 0) (Y 0)
  have hTrace : Complex.normSq (A 1 1 + A 2 2 + A 3 3) ≤ (2 - τ) * m := by
    let f (i : Fin 3 × Fin r) := X i.1.succ i.2
    let g (i : Fin 3 × Fin r) := Y i.1.succ i.2
    have hf : (∑ i, Complex.normSq (f i)) = m := by
      rw [show m = ‖tripletRows X‖ ^ 2 by rfl, frobenius_sq_eq_sum_normSq]
      rw [Fintype.sum_prod_type]
      rfl
    have hg : (∑ i, Complex.normSq (g i)) = (r : ℝ) - τ := by
      rw [Fintype.sum_prod_type]
      change (∑ i, ∑ a, Complex.normSq (tripletRows Y i a)) = (r : ℝ) - τ
      rw [← frobenius_sq_eq_sum_normSq (tripletRows Y)]
      simpa [τ] using frobenius_sq_tripletRows Y hY
    have hcoe : (∑ i, f i * star (g i)) = A 1 1 + A 2 2 + A 3 3 := by
      simp [Fintype.sum_prod_type, Fin.sum_univ_three, f, g, hA, Matrix.mul_apply,
        Matrix.conjTranspose_apply]
    have hbase := coefficient_pair f g
    rw [hcoe, hf, hg, mul_comm m] at hbase
    have hr' : (r : ℝ) ≤ 2 := by exact_mod_cast hRank.le.trans hr
    exact hbase.trans (mul_le_mul_of_nonneg_right (sub_le_sub_right hr' τ) hm)
  have hSkew' : tripletSkewSq A ≤ (2 - τ) * m := by
    rw [norm_sq_skew_tripletBlock] at hSkew
    change tripletSkewSq A / 2 ≤ (2 - τ) * m / 2 at hSkew
    linarith
  exact negative_sector_upper_of_support A τ n m hτ₀ hτ₁ hn hnorm hSinglet hTrace hSkew'

private theorem negative_factor_nonneg_iff (u : ℝ) :
    0 ≤ (1 - 4 * u * negativeSlope) / 16 ↔ u ≤ (Real.sqrt 13 - 3) / 4 := by
  have hSlopePos : 0 < negativeSlope := lt_trans (by norm_num) one_lt_negativeSlope
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 13 by norm_num)
  have hmul : ((Real.sqrt 13 - 3) / 4) * (4 * negativeSlope) = 1 := by
    unfold negativeSlope
    nlinarith
  constructor
  · intro hu
    have hzero := (le_div_iff₀ (show (0 : ℝ) < 16 by norm_num)).mp hu
    apply (mul_le_mul_iff_of_pos_right (show 0 < 4 * negativeSlope by positivity)).1
    rw [hmul]
    nlinarith
  · intro hu
    have h := mul_le_mul_of_nonneg_right hu (show 0 ≤ 4 * negativeSlope by positivity)
    rw [hmul] at h
    exact div_nonneg (by nlinarith) (by norm_num)

/-- The negative ray has this sharp Frobenius-scaled Choi floor on all rank-two tests. -/
theorem negative_normalizedChoi_rank_two_floor
    (c : Bool) (u : ℝ) (hu : 0 ≤ u) (A : Matrix Site Site ℂ) (hr : A.rank ≤ 2) :
    ((frobSq A * ((1 - 4 * u * negativeSlope) / 16) : ℝ) : ℂ) ≤
      pairing (normalizedChoi c (-u)) A := by
  obtain ⟨B, hBrank, hnorm, hpair⟩ := normalized_rank_test c (-u) A
  rw [hpair, hnorm, Complex.real_le_real]
  have hbound := negative_sector_rank_two_bound (hBrank.trans hr)
  have hscale := mul_nonneg hu (sub_nonneg.mpr hbound)
  nlinarith

private theorem twiceSlope_pos : 0 < 2 * negativeSlope := by
  unfold negativeSlope
  positivity

private theorem twiceSlope_sq : (2 * negativeSlope) ^ 2 = 3 * (2 * negativeSlope) + 1 := by
  nlinarith only [negativeSlope_sq]

/-- Singlet entry and the rank-one projector onto the circular triplet line. -/
private noncomputable def circularWitness : Matrix Site Site ℂ :=
  !![((2 * negativeSlope : ℝ) : ℂ), 0, 0, 0;
     0, 1/2, -Complex.I/2, 0;
     0, Complex.I/2, 1/2, 0;
     0, 0, 0, 0]

private theorem circularWitness_rank : circularWitness.rank = 2 := by
  let a : ℂ := ((2 * negativeSlope : ℝ) : ℂ)
  let B : Matrix Site (Fin 2) ℂ := !![a, 0; 0, 1; 0, Complex.I; 0, 0]
  let C : Matrix (Fin 2) Site ℂ := !![1, 0, 0, 0; 0, 1/2, -Complex.I/2, 0]
  have hfactor : B * C = circularWitness := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [B, C, Matrix.mul_apply, Fin.sum_univ_two, circularWitness, a]
    · exact (div_eq_mul_inv _ _).symm
    · rw [div_eq_mul_inv, ← mul_assoc, mul_neg, ← pow_two, Complex.I_sq, neg_neg, one_mul]
  have hupper : circularWitness.rank ≤ 2 := by
    rw [← hfactor]
    exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)
  let pick : Fin 2 → Site := ![0, 1]
  have hminor := Matrix.rank_submatrix_le circularWitness pick pick
  have hdet : (circularWitness.submatrix pick pick).det ≠ 0 := by
    rw [Matrix.det_fin_two]
    change a * (1/2) - 0 * 0 ≠ 0
    rw [mul_zero, sub_zero]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr twiceSlope_pos.ne') (by norm_num)
  rw [Matrix.rank_of_det_ne_zero hdet, Fintype.card_fin] at hminor
  exact le_antisymm hupper hminor

private theorem circularWitness_frobSq : frobSq circularWitness = (2 * negativeSlope)^2 + 1 := by
  norm_num [frobSq, circularWitness, Fin.sum_univ_four, Complex.normSq_apply,
    Complex.div_re, Complex.div_im]
  ring

private theorem circularWitness_sector :
    -(pairing sector2 circularWitness).re / 2 = negativeSlope * frobSq circularWitness := by
  rw [negative_sector_pairing, circularWitness_frobSq]
  have hs := twiceSlope_sq
  have hs' := congrArg (fun z : ℝ => 2 * negativeSlope * z) hs
  norm_num [circularWitness, tripletTrace, mixedSymmetricSq, tripletSkewSq,
    Complex.normSq_apply, Complex.div_re, Complex.div_im, Complex.star_def,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_re]
  nlinarith

/-- A circular triplet line and the singlet give a unit rank-two test attaining the floor. -/
theorem negative_choi_witness_unit (c : Bool) (u : ℝ) :
    ∃ A : Matrix Site Site ℂ, A.rank = 2 ∧ frobSq A = 1 ∧
      pairing (normalizedChoi c (-u)) A = (((1 - 4 * u * negativeSlope) / 16 : ℝ) : ℂ) := by
  let A := unitFrame c * circularWitness * (unitFrame c)ᴴ
  obtain ⟨hr, hn, hp⟩ := normalized_rank_test_transport c (-u) circularWitness
  have hnA : frobSq A = frobSq circularWitness := hn
  have hnpos : 0 < frobSq A := by rw [hnA, circularWitness_frobSq]; positivity
  have hpA : pairing (normalizedChoi c (-u)) A =
      ((frobSq A * ((1 - 4 * u * negativeSlope) / 16) : ℝ) : ℂ) := by
    change pairing (normalizedChoi c (-u)) A = _ at hp ⊢
    rw [hp, hnA]
    apply congrArg Complex.ofReal
    have hs : (pairing sector2 circularWitness).re =
        -2 * negativeSlope * frobSq circularWitness := by
      linarith only [circularWitness_sector]
    rw [hs]
    ring
  obtain ⟨B, hB, hunit, hvalue⟩ := exists_unit_rank_test_of_pos _ A _ hnpos hpA
  exact ⟨B, hB.trans (hr.trans circularWitness_rank), hunit, hvalue⟩

/-- Two-positivity on the negative ray holds precisely up to its circular cutoff. -/
theorem negative_qubit_amplification_iff (c : Bool) (u : ℝ) (hu : 0 ≤ u) :
    (∀ M, M.PosSemidef → (amplify 2 c (-u) M).PosSemidef) ↔
      u ≤ (Real.sqrt 13 - 3) / 4 := by
  rw [amplify_psd_iff_rank_test]
  constructor
  · intro h
    obtain ⟨A, hr, _, hvalue⟩ := negative_choi_witness_unit c u
    have hp := h A hr.le
    rw [hvalue] at hp
    exact (negative_factor_nonneg_iff u).mp (Complex.zero_le_real.mp hp)
  · intro h A hr
    have hn : 0 ≤ frobSq A :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => Complex.normSq_nonneg (A i j)
    have hcut := (negative_factor_nonneg_iff u).mpr h
    exact (Complex.zero_le_real.mpr (mul_nonneg hn hcut)).trans
      (negative_normalizedChoi_rank_two_floor c u hu A hr)

/-- The calibrated cyclic map has a closed signed interval of qubit positive scales. -/
theorem cyclic_qubit_amplification_signed_iff (t : ℝ) :
    (∀ M, M.PosSemidef → (amplify 2 true t M).PosSemidef) ↔
      (3 - Real.sqrt 13) / 4 ≤ t ∧ t ≤ (5 - Real.sqrt 17) / 4 := by
  have hLeft : (3 - Real.sqrt 13) / 4 ≤ 0 := by
    linarith [Real.lt_sqrt_of_sq_lt (show (3 : ℝ)^2 < 13 by norm_num)]
  have hRight : 0 ≤ (5 - Real.sqrt 17) / 4 := by
    linarith [Real.sqrt_lt_sqrt (show (0 : ℝ) ≤ 17 by norm_num)
      (show (17 : ℝ) < 25 by norm_num), show Real.sqrt (25 : ℝ) = 5 by norm_num]
  by_cases ht : 0 ≤ t
  · rw [cyclic_qubit_amplification_iff t ht, and_iff_right (hLeft.trans ht)]
  · have hneg := negative_qubit_amplification_iff true (-t) (neg_nonneg.mpr (le_of_not_ge ht))
    rw [neg_neg] at hneg
    rw [hneg, and_iff_left ((le_of_not_ge ht).trans hRight)]
    constructor <;> intro h <;> linarith

end D5.S3.Quantum.QuantumChannels.CyclicPauli
