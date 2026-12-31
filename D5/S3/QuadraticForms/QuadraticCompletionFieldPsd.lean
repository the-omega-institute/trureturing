/- GID: D5/S3/QuadraticForms/QuadraticCompletionFieldPsd
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/QuadraticCompletionFieldPsd
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact PSD existence, rank four and every positive rational quadratic parameter for the literal missing-pair Gram pencil. -/
import D5.S3.QuadraticForms.QuadraticCompletionFields
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Matrix
open scoped Matrix BigOperators
set_option autoImplicit false
noncomputable section
namespace D5.S3.QuadraticForms.QuadraticCompletionFieldPsd

private theorem posDef_two (a b c : ℝ) (ha : 0 < a) (hd : 0 < a*c-b^2) :
    ( !![a,b;b,c] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  apply Matrix.PosDef.of_dotProduct_mulVec_pos
  · apply Matrix.isHermitian_iff_isSymm.mpr
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  · intro x hx
    have he : star x ⬝ᵥ (!![a,b;b,c] : Matrix (Fin 2) (Fin 2) ℝ) *ᵥ x =
        a*(x 0+b/a*x 1)^2+(a*c-b^2)/a*(x 1)^2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_succ]
      field_simp
      ring
    rw [he]
    have hcoef : 0 < (a*c-b^2)/a := div_pos hd ha
    by_cases h1 : x 1 = 0
    · have h0 : x 0 ≠ 0 := by
        intro h0
        apply hx
        ext i
        fin_cases i <;> assumption
      simp [h1]
      exact mul_pos ha (sq_pos_of_ne_zero h0)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha.le (sq_nonneg _))
        (mul_pos hcoef (sq_pos_of_ne_zero h1))

private theorem block_psd {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m m ℝ} {B : Matrix n n ℝ} (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (fromBlocks A 0 0 B).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · exact Matrix.IsHermitian.fromBlocks hA.isHermitian (by simp) hB.isHermitian
  · intro x
    rw [star_trivial, Matrix.fromBlocks_mulVec]
    simp only [Matrix.zero_mulVec, add_zero, zero_add]
    rw [← Sum.elim_comp_inl_inr x, sumElim_dotProduct_sumElim]
    exact add_nonneg (by simpa using hA.dotProduct_mulVec_nonneg (x ∘ Sum.inl))
      (by simpa using hB.dotProduct_mulVec_nonneg (x ∘ Sum.inr))

private theorem congruence_psd_of_rightInverse {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] (G : Matrix m m ℝ) (P : Matrix m n ℝ) (Q : Matrix n m ℝ)
    (hPQ : P * Q = 1) (h : (P.transpose * G * P).PosSemidef) : G.PosSemidef := by
  have h' := h.conjTranspose_mul_mul_same Q
  have he : Q.transpose * (P.transpose * G * P) * Q = G := by
    calc
      _ = (P*Q).transpose * G * (P*Q) := by
        rw [Matrix.transpose_mul]
        simp only [Matrix.mul_assoc]
      _ = G := by simp [hPQ]
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, he] at h'
  exact h'

open D5.S3.QuadraticForms.QuadraticCompletionFields

/-- An explicit rational basis for the remaining two-dimensional block. -/
def complementColumns (d : ℝ) : Matrix (Fin 6) (Fin 2) ℝ :=
  !![-10,-2; -2*d^2+18*d-6,34-4*d; 11-2*d,-1;
      2*d-6,2; 2*d-16,0; 0,2*d-16]

def complementForm (d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![4*(8*d^2-73*d-3),2*(4*d^2-33*d-22);
     2*(4*d^2-33*d-22),4*(4*d-35)]

theorem complement_gram (d : ℝ) :
    (complementColumns d).transpose * exchange * complementColumns d = complementForm d := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [complementColumns, complementForm, exchange, Matrix.transpose_apply,
      Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem complement_cross_zero (t : ℝ) :
    (kernelColumns t).transpose * exchange * complementColumns (t^2) = 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [kernelColumns, complementColumns, exchange, Matrix.transpose_apply,
      Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

theorem complementForm_det (d : ℝ) :
    (complementForm d).det = -4*(d-8)^2*den d := by
  rw [Matrix.det_fin_two]
  norm_num [complementForm, den]
  ring

theorem den_neg (t : ℝ) (hlo : 2 < t) (hhi : t < 5/2) :
    den (t^2) < 0 := by
  have hd0 : 4 < t^2 := by nlinarith
  have hd1 : t^2 < 25/4 := by nlinarith
  have hp : 0 < (t^2-4)*(25/4-t^2) := mul_pos (by linarith) (by linarith)
  rw [den]
  nlinarith

theorem conjugate_form_posDef (t : ℝ) (hlo : 2 < t) (hhi : t < 5/2) :
    (pairedForm (-t)).PosDef := by
  have hpoly : 4*t^2-12*t+1 < 0 := by
    have hh := mul_pos (sub_pos.mpr hlo) (sub_pos.mpr hhi)
    nlinarith
  have hdet : 0 < (pairedForm (-t)).det := by
    rw [pairedForm_det]
    have h : -4*(-t)^4 < 0 := by nlinarith [pow_pos (by linarith : 0 < t) 4]
    have hp : 4*(-t)^2+12*(-t)+1 < 0 := by nlinarith
    exact mul_pos_of_neg_of_neg h hp
  apply posDef_two
  · have h : 0 < t^3 := pow_pos (by linarith) 3
    nlinarith
  · rw [Matrix.det_fin_two] at hdet
    simpa [pairedForm, pow_two] using hdet

theorem neg_complement_posDef (t : ℝ) (hlo : 2 < t) (hhi : t < 5/2) :
    (-complementForm (t^2)).PosDef := by
  have hd0 : 4 < t^2 := by nlinarith
  have hd1 : t^2 < 25/4 := by nlinarith
  have hp : 0 < (t^2-4)*(25/4-t^2) := mul_pos (by linarith) (by linarith)
  have ha : 0 < -4*(8*(t^2)^2-73*t^2-3) := by nlinarith
  have hdet : 0 < (complementForm (t^2)).det := by
    rw [complementForm_det]
    have h : -4*(t^2-8)^2 < 0 := by
      have hn : t^2-8 ≠ 0 := by linarith
      nlinarith [sq_pos_of_ne_zero hn]
    exact mul_pos_of_neg_of_neg h (den_neg t hlo hhi)
  have he : (-complementForm (t^2)) =
      !![-(4*(8*(t^2)^2-73*t^2-3)), -(2*(4*(t^2)^2-33*t^2-22));
         -(2*(4*(t^2)^2-33*t^2-22)), -(4*(4*t^2-35))] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he]
  apply posDef_two
  · linarith
  · rw [Matrix.det_fin_two] at hdet
    simp only [complementForm] at hdet
    nlinarith

set_option maxHeartbeats 1000000 in
theorem numer_complement (t : ℝ) :
    numer (t^2) * complementColumns (t^2) =
      (-3 * den (t^2)) • (exchange * complementColumns (t^2)) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [numer, den, complementColumns, exchange, Matrix.mul_apply,
      Fin.sum_univ_succ] <;> ring

theorem pencil_complement (d : ℚ) (t : ℝ) (hdt : (d : ℝ) = t^2)
    (hlo : 2 < t) (hhi : t < 5/2) :
    pencil (rationalBase d) t * complementColumns (t^2) =
      (t-3) • (exchange * complementColumns (t^2)) := by
  have hn := den_nonzero t hlo hhi
  rw [pencil, realCast_rationalBase, hdt, Matrix.add_mul, Matrix.smul_mul,
    Matrix.smul_mul, numer_complement, smul_smul]
  have hs : (den (t^2))⁻¹ * (-3 * den (t^2)) = -3 := by field_simp
  rw [hs, ← add_smul]
  congr 1
  ring

theorem pencil_conjugate (d : ℚ) (t : ℝ) (hdt : (d : ℝ) = t^2)
    (hlo : 2 < t) (hhi : t < 5/2) :
    pencil (rationalBase d) t * kernelColumns (-t) =
      (2*t) • (exchange * kernelColumns (-t)) := by
  have hn := den_nonzero t hlo hhi
  have hk := numer_kernel (-t)
  simp only [neg_sq, neg_neg] at hk
  rw [pencil, realCast_rationalBase, hdt, Matrix.add_mul, Matrix.smul_mul,
    Matrix.smul_mul, hk, smul_smul]
  have hs : (den (t^2))⁻¹ * (t * den (t^2)) = t := by field_simp
  rw [hs, ← add_smul]
  congr 1
  ring

abbrev Slots := Fin 2 ⊕ (Fin 2 ⊕ Fin 2)

def basisColumns (t : ℝ) : Matrix (Fin 6) Slots ℝ :=
  fun i => Sum.elim (kernelColumns t i)
    (Sum.elim (kernelColumns (-t) i) (complementColumns (t^2) i))

def threeBlocks (A B C : Matrix (Fin 2) (Fin 2) ℝ) : Matrix Slots Slots ℝ :=
  fromBlocks A 0 0 (fromBlocks B 0 0 C)

theorem exchange_transpose : exchange.transpose = exchange := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

theorem cross_complement_reverse (t : ℝ) :
    (complementColumns (t^2)).transpose * exchange * kernelColumns t = 0 := by
  have h := congrArg Matrix.transpose (complement_cross_zero t)
  simpa [Matrix.transpose_mul, Matrix.mul_assoc, exchange_transpose] using h

theorem basis_exchange (t : ℝ) :
    (basisColumns t).transpose * exchange * basisColumns t =
      threeBlocks (pairedForm t) (pairedForm (-t)) (complementForm (t^2)) := by
  have h12 := conjugate_cross_zero t
  have h21 := conjugate_cross_zero (-t)
  simp only [neg_neg] at h21
  have h13 := complement_cross_zero t
  have h23 := complement_cross_zero (-t)
  simp only [neg_sq] at h23
  have h31 := cross_complement_reverse t
  have h32 := cross_complement_reverse (-t)
  simp only [neg_sq] at h32
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  · exact congrFun (congrFun (exchange_gram t) i) j
  · exact congrFun (congrFun h12 i) j
  · exact congrFun (congrFun h13 i) j
  · exact congrFun (congrFun h21 i) j
  · exact congrFun (congrFun (exchange_gram (-t)) i) j
  · exact congrFun (congrFun h23 i) j
  · exact congrFun (congrFun h31 i) j
  · exact congrFun (congrFun h32 i) j
  · exact congrFun (congrFun (complement_gram (t^2)) i) j

theorem threeBlocks_det (A B C : Matrix (Fin 2) (Fin 2) ℝ) :
    (threeBlocks A B C).det = A.det * B.det * C.det := by
  rw [threeBlocks, Matrix.det_fromBlocks_zero₂₁, Matrix.det_fromBlocks_zero₂₁]
  ring

theorem basis_exchange_det_ne_zero (t : ℝ) (hlo : 2 < t) (hhi : t < 5/2) :
    ((basisColumns t).transpose * exchange * basisColumns t).det ≠ 0 := by
  rw [basis_exchange, threeBlocks_det]
  have h0 : (pairedForm t).det ≠ 0 := by
    rw [pairedForm_det]
    have hp : 0 < t^4 := pow_pos (by linarith) 4
    have hq : 0 < 4*t^2+12*t+1 := by positivity
    exact mul_ne_zero (by linarith) hq.ne'
  have h1 : (pairedForm (-t)).det ≠ 0 := (conjugate_form_posDef t hlo hhi).det_pos.ne'
  have h2 : (complementForm (t^2)).det ≠ 0 := by
    rw [complementForm_det]
    have hlt : t^2 < 25/4 := by nlinarith
    have hn : t^2-8 ≠ 0 := by linarith
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) (den_nonzero t hlo hhi)
  exact mul_ne_zero (mul_ne_zero h0 h1) h2

theorem basis_surjective (t : ℝ) (hlo : 2 < t) (hhi : t < 5/2) :
    Function.Surjective (basisColumns t).mulVec := by
  have hi : Function.Injective (basisColumns t).mulVec := by
    intro x y h
    apply Matrix.mulVec_injective_of_det_ne_zero (basis_exchange_det_ne_zero t hlo hhi)
    simp only [← Matrix.mulVec_mulVec, h]
  have hdim : Module.finrank ℝ (Slots → ℝ) = Module.finrank ℝ (Fin 6 → ℝ) := by
    simp [Slots]
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim
    (f := (basisColumns t).mulVecLin)).mp hi

theorem basis_pencil (d : ℚ) (t : ℝ) (hdt : (d : ℝ) = t^2)
    (hlo : 2 < t) (hhi : t < 5/2) :
    (basisColumns t).transpose * pencil (rationalBase d) t * basisColumns t =
      threeBlocks 0 ((2*t) • pairedForm (-t)) ((t-3) • complementForm (t^2)) := by
  let G := pencil (rationalBase d) t
  let V := kernelColumns t
  let U := kernelColumns (-t)
  let L := complementColumns (t^2)
  have p0 : G*V=0 := rationalBase_kernel d t hdt hlo hhi
  have p1 : G*U=(2*t) • (exchange*U) := pencil_conjugate d t hdt hlo hhi
  have p2 : G*L=(t-3) • (exchange*L) := pencil_complement d t hdt hlo hhi
  have c01 : V.transpose * exchange * U = 0 := conjugate_cross_zero t
  have c02 : V.transpose * exchange * L = 0 := complement_cross_zero t
  have c12 : U.transpose * exchange * L = 0 := by
    simpa [U,L] using complement_cross_zero (-t)
  have c21 : L.transpose * exchange * U = 0 := by
    simpa [L,U] using cross_complement_reverse (-t)
  have g00 : V.transpose*G*V=0 := by rw [Matrix.mul_assoc,p0,Matrix.mul_zero]
  have g10 : U.transpose*G*V=0 := by rw [Matrix.mul_assoc,p0,Matrix.mul_zero]
  have g20 : L.transpose*G*V=0 := by rw [Matrix.mul_assoc,p0,Matrix.mul_zero]
  have g01 : V.transpose*G*U=0 := by
    rw [Matrix.mul_assoc,p1,Matrix.mul_smul,← Matrix.mul_assoc,c01,smul_zero]
  have g02 : V.transpose*G*L=0 := by
    rw [Matrix.mul_assoc,p2,Matrix.mul_smul,← Matrix.mul_assoc,c02,smul_zero]
  have g12 : U.transpose*G*L=0 := by
    rw [Matrix.mul_assoc,p2,Matrix.mul_smul,← Matrix.mul_assoc,c12,smul_zero]
  have g21 : L.transpose*G*U=0 := by
    rw [Matrix.mul_assoc,p1,Matrix.mul_smul,← Matrix.mul_assoc,c21,smul_zero]
  have g11 : U.transpose*G*U = (2*t) • pairedForm (-t) := by
    rw [Matrix.mul_assoc,p1,Matrix.mul_smul,← Matrix.mul_assoc]
    exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => (2*t) • A) (exchange_gram (-t))
  have g22 : L.transpose*G*L = (t-3) • complementForm (t^2) := by
    rw [Matrix.mul_assoc,p2,Matrix.mul_smul,← Matrix.mul_assoc]
    exact congrArg (fun A : Matrix (Fin 2) (Fin 2) ℝ => (t-3) • A) (complement_gram (t^2))
  ext i j
  rcases i with i | (i | i) <;> rcases j with j | (j | j)
  · exact congrFun (congrFun g00 i) j
  · exact congrFun (congrFun g01 i) j
  · exact congrFun (congrFun g02 i) j
  · exact congrFun (congrFun g10 i) j
  · exact congrFun (congrFun g11 i) j
  · exact congrFun (congrFun g12 i) j
  · exact congrFun (congrFun g20 i) j
  · exact congrFun (congrFun g21 i) j
  · exact congrFun (congrFun g22 i) j

theorem lower_blocks_psd (t : ℝ) (hlo : 2 < t) (hhi : t < 5/2) :
    (((2*t) • pairedForm (-t))).PosSemidef ∧
    (((t-3) • complementForm (t^2))).PosSemidef := by
  constructor
  · exact (conjugate_form_posDef t hlo hhi).posSemidef.smul (by linarith)
  · have he : (t-3) • complementForm (t^2) =
        (3-t) • (-complementForm (t^2)) := by
      rw [smul_neg, ← neg_smul]
      congr 1
      ring
    rw [he]
    exact (neg_complement_posDef t hlo hhi).posSemidef.smul (by linarith)

theorem pencil_psd (d : ℚ) (t : ℝ) (hdt : (d : ℝ) = t^2)
    (hlo : 2 < t) (hhi : t < 5/2) :
    (pencil (rationalBase d) t).PosSemidef := by
  obtain ⟨Q,hPQ⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (basis_surjective t hlo hhi)
  apply congruence_psd_of_rightInverse _ (basisColumns t) Q hPQ
  rw [basis_pencil d t hdt hlo hhi, threeBlocks]
  have hb := lower_blocks_psd t hlo hhi
  exact block_psd Matrix.PosSemidef.zero (block_psd hb.1 hb.2)

theorem threeBlocks_zero_rank (B C : Matrix (Fin 2) (Fin 2) ℝ)
    (hB : B.det ≠ 0) (hC : C.det ≠ 0) :
    (threeBlocks 0 B C).rank = 4 := by
  let lower : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ := fromBlocks B 0 0 C
  let A := threeBlocks 0 B C
  have hd : lower.det ≠ 0 := by
    change (fromBlocks B 0 0 C).det ≠ 0
    rw [Matrix.det_fromBlocks_zero₂₁]
    exact mul_ne_zero hB hC
  have hr : lower.rank = 4 := by simpa using Matrix.rank_of_det_ne_zero hd
  have hlo : 4 ≤ A.rank := by
    have h := Matrix.rank_submatrix_le A (Sum.inr : Fin 2 ⊕ Fin 2 → Slots) Sum.inr
    change lower.rank ≤ A.rank at h
    simpa [hr] using h
  have hhi : A.rank ≤ 4 := by
    let s : Finset Slots := Finset.univ.image (Sum.inr : Fin 2 ⊕ Fin 2 → Slots)
    have hcard : s.card = 4 := by
      change (Finset.univ.image (Sum.inr : Fin 2 ⊕ Fin 2 → Slots)).card = 4
      rw [Finset.card_image_of_injective _ Sum.inr_injective]
      simp
    rw [← hcard]
    apply Matrix.rank_le_card_of_support_subset A s
    intro i hi
    rcases i with i | i
    · exfalso
      change A.row (Sum.inl i) ≠ 0 at hi
      apply hi
      ext j
      cases j <;> rfl
    · exact Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩
  exact Nat.le_antisymm hhi hlo

theorem basis_congruence_rank {G : Matrix (Fin 6) (Fin 6) ℝ} (t : ℝ)
    (hlo : 2 < t) (hhi : t < 5/2) :
    G.rank = ((basisColumns t).transpose * G * basisColumns t).rank := by
  obtain ⟨Q,hPQ⟩ := Matrix.mulVec_surjective_iff_exists_right_inverse.mp
    (basis_surjective t hlo hhi)
  let P := basisColumns t
  have he : Q.transpose * (P.transpose * G * P) * Q = G := by
    calc
      _ = (P*Q).transpose * G * (P*Q) := by rw [Matrix.transpose_mul]; simp only [Matrix.mul_assoc]
      _ = G := by simp [P,hPQ]
  apply Nat.le_antisymm
  · change G.rank ≤ (P.transpose * G * P).rank
    calc
      G.rank = (Q.transpose * (P.transpose * G * P) * Q).rank := by rw [he]
      _ ≤ (Q.transpose * (P.transpose * G * P)).rank := Matrix.rank_mul_le_left _ _
      _ ≤ (P.transpose * G * P).rank := Matrix.rank_mul_le_right _ _
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem pencil_rank_four (d : ℚ) (t : ℝ) (hdt : (d : ℝ) = t^2)
    (hlo : 2 < t) (hhi : t < 5/2) :
    (pencil (rationalBase d) t).rank = 4 := by
  rw [basis_congruence_rank t hlo hhi, basis_pencil d t hdt hlo hhi]
  apply threeBlocks_zero_rank
  · rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (by linarith)) (conjugate_form_posDef t hlo hhi).det_pos.ne'
  · rw [Matrix.det_smul, complementForm_det]
    have hd : t^2 < 25/4 := by nlinarith
    have hn : t^2-8 ≠ 0 := by linarith
    exact mul_ne_zero (pow_ne_zero _ (by linarith))
      (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ hn)) (den_nonzero t hlo hhi))

/-- Full actual six-vertex real PSD existence and uniqueness, exact rank four,
and absence of rational completions when the parameter is irrational. -/
theorem explicit_quadratic_completion (d : ℚ) (t : ℝ) (hdt : (d : ℝ) = t^2)
    (hlo : 2 < t) (hhi : t < 5/2) (hirr : Irrational t) :
    (pencil (rationalBase d) t).PosSemidef ∧
    (pencil (rationalBase d) t).rank = 4 ∧
    (∀ Y : Matrix (Fin 6) (Fin 6) ℝ, Y.PosSemidef →
      Agrees (pencil (rationalBase d) t) Y → Y = pencil (rationalBase d) t) ∧
    (∀ C : Matrix (Fin 6) (Fin 6) ℚ, (realCast C).PosSemidef →
      (∀ i j, j ≠ partner i → C i j = rationalBase d i j) → False) :=
  ⟨pencil_psd d t hdt hlo hhi, pencil_rank_four d t hdt hlo hhi,
    fun Y hY h => unique_psd_completion _ Y t hlo (rationalBase_kernel d t hdt hlo hhi) hY h,
    fun C hC h => rational_family_no_rational d t hdt hlo hhi hirr C hC h⟩

/-- Every positive rational nonsquare supplies a rescaled square root in the
strict valid parameter interval. Its corresponding unique Gram completion
has rank four, and all missing entries contain the rescaled root. -/
theorem all_real_quadratic_parameters (d : ℚ) (hd : 0 < d)
    (hirr : Irrational (Real.sqrt (d : ℝ))) :
    ∃ u : ℚ, 0 < u ∧
      ∃ t : ℝ, t = (u : ℝ) * Real.sqrt (d : ℝ) ∧
      2 < t ∧ t < 5/2 ∧
      (pencil (rationalBase (u^2*d)) t).PosSemidef ∧
      (pencil (rationalBase (u^2*d)) t).rank = 4 ∧
      (∀ Y : Matrix (Fin 6) (Fin 6) ℝ, Y.PosSemidef →
        Agrees (pencil (rationalBase (u^2*d)) t) Y →
        Y = pencil (rationalBase (u^2*d)) t) ∧
      (∀ C : Matrix (Fin 6) (Fin 6) ℚ, (realCast C).PosSemidef →
        (∀ i j, j ≠ partner i → C i j = rationalBase (u^2*d) i j) → False) := by
  have hdR : 0 < (d : ℝ) := by exact_mod_cast hd
  have hs : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.2 hdR
  have hinterval : (2:ℝ) / Real.sqrt (d : ℝ) <
      (5/2:ℝ) / Real.sqrt (d : ℝ) := div_lt_div_of_pos_right (by norm_num) hs
  obtain ⟨u,hu,hv⟩ := exists_rat_btwn hinterval
  have huR : 0 < (u:ℝ) := lt_trans (div_pos (by norm_num) hs) hu
  have huQ : 0 < u := by exact_mod_cast huR
  let t := (u:ℝ) * Real.sqrt (d:ℝ)
  have hlo : 2 < t := (div_lt_iff₀ hs).mp hu
  have hhi : t < 5/2 := (lt_div_iff₀ hs).mp hv
  have ht : (((u^2*d : ℚ)) : ℝ) = t^2 := by
    dsimp [t]
    push_cast
    rw [mul_pow, Real.sq_sqrt hdR.le]
  have htI : Irrational t := hirr.ratCast_mul huQ.ne'
  exact ⟨u,huQ,t,rfl,hlo,hhi,explicit_quadratic_completion _ t ht hlo hhi htI⟩

#print axioms complement_gram
#print axioms complement_cross_zero
#print axioms complementForm_det
#print axioms den_neg
#print axioms conjugate_form_posDef
#print axioms neg_complement_posDef
#print axioms numer_complement
#print axioms pencil_complement
#print axioms pencil_conjugate
#print axioms exchange_transpose
#print axioms cross_complement_reverse
#print axioms basis_exchange
#print axioms threeBlocks_det
#print axioms basis_exchange_det_ne_zero
#print axioms basis_surjective
#print axioms basis_pencil
#print axioms lower_blocks_psd
#print axioms pencil_psd
#print axioms threeBlocks_zero_rank
#print axioms basis_congruence_rank
#print axioms pencil_rank_four
#print axioms explicit_quadratic_completion
#print axioms all_real_quadratic_parameters

end D5.S3.QuadraticForms.QuadraticCompletionFieldPsd
