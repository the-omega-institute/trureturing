/- GID: D5/S3/QuadraticForms/CoordinateDescentThree
   generality: I
   mirror-B: D5/B/S3/QuadraticForms/CoordinateDescentThree
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The structured projection AM-GM inequality for three scalar coordinates. -/

import D5.S3.Quantum.Matrix.ProjectionAMGMRefutation
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Abel
import Mathlib.Algebra.Order.Star.Real

/-
Source: Sun, Luo, and Ye, arXiv:1503.06387v3, equation (37) and Claim 4.1
(51a,b). The restricted three-coordinate assertion is a source-motivated partial
target, not a separately named published conjecture. The projection/Gram bridge
is known algebra; the proposed new content is the uniform determinant estimate.

Per-declaration proof-shape assessment:
* gramDifference: definition consumed by determinant_positive,
  gram_difference_psd and projection_difference_identity.
* determinant_positive: proposed content; a uniform nonlinear estimate on the
  open correlation domain, consumed by gram_difference_psd. Its determinant
  identity alone is bind-only and is not the proposed escape witness.
* second_minor_positive: proposed content estimate, consumed by gram_difference_psd.
* ternary_psd: bind-only completing-square helper, consumed by gram_difference_psd.
* gram_difference_psd: bind-only assembly, consumed by result.
* symProd_three: bind-only permutation expansion, consumed by
  projection_difference_identity.
* projection_difference_identity: bind-only source bridge, consumed by result.
* result: proposed content through the live determinant estimate.
Proposed admission_basis: escape-witness; semantic classification remains
unverified by independent review. No open-problem-resolution basis is claimed.
The direct frozen dependency is D5/S3/Quantum/Matrix/ProjectionAMGMRefutation,
statement_id sha256:cc42ea0b580f00643a8530c80d1b06b305c4c05b2f16f6bda80179bd72fa4ce3;
only its meanProj and symProd definitions are reused, not its refutation.
Utility: none. Every theorem is uniform in real vectors or real coefficients;
none is a finite enumeration, checker, numerical reduction or certified instance.
The unfinished source-bound registration audit is not validated.
-/

open Matrix
open scoped BigOperators

namespace D5.S3.QuadraticForms.CoordinateDescentThree

open D5.S3.Quantum.Matrix.ProjectionAMGMRefutation (meanProj symProd)

noncomputable section

private def gramDifference (x y z : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![16 - 2 * (x ^ 2 + y ^ 2), -13 * x + 7 * y * z, -13 * y + 7 * x * z;
     -13 * x + 7 * y * z, 16 - 2 * (x ^ 2 + z ^ 2), -13 * z + 7 * x * y;
     -13 * y + 7 * x * z, -13 * z + 7 * x * y, 16 - 2 * (y ^ 2 + z ^ 2)]

private theorem determinant_positive (x y z : ℝ)
    (hx : x ^ 2 ≤ 1) (hy : y ^ 2 ≤ 1) (hz : z ^ 2 ≤ 1)
    (hδ : 0 < 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2) :
    0 < (gramDifference x y z).det := by
  let p := x ^ 2 + y ^ 2 + z ^ 2
  let q := x * y * z
  let r := x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2
  have hp : 0 ≤ p := by dsimp [p]; positivity
  have hδ' : 0 < 1 + 2 * q - p := by dsimp [p, q]; nlinarith
  have hxy : x ^ 2 * y ^ 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hx (sq_nonneg y)
    nlinarith
  have hq2 : q ^ 2 ≤ 1 := by
    have := mul_le_mul_of_nonneg_right hxy (sq_nonneg z)
    dsimp [q]
    nlinarith
  have hql : -(1 / 2 : ℝ) ≤ q := by nlinarith
  have hqu : q ≤ 1 := by nlinarith [sq_nonneg (q - 1)]
  have hT : 0 ≤ 1 - p + r - q ^ 2 := by
    have := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy))
      (sub_nonneg.mpr hz)
    dsimp [p, q, r]
    nlinarith
  have hK : 0 < 1342 - 154 * p + 1694 * q - 90 * q ^ 2 := by
    nlinarith
  have hL : 0 ≤ 12 + 11 * q - 5 * q ^ 2 := by nlinarith
  have hfirst : 0 ≤ (2322 + 90 * p) * (1 - p + r - q ^ 2) :=
    mul_nonneg (by positivity) hT
  have hsecond : 0 < (1 + 2 * q - p) * (1342 - 154 * p + 1694 * q - 90 * q ^ 2) :=
    mul_pos hδ' hK
  have hthird : 0 ≤ 36 * (1 - q) * (12 + 11 * q - 5 * q ^ 2) :=
    mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr hqu)) hL
  have identity : (gramDifference x y z).det =
      (2322 + 90 * p) * (1 - p + r - q ^ 2) +
      (1 + 2 * q - p) * (1342 - 154 * p + 1694 * q - 90 * q ^ 2) +
      36 * (1 - q) * (12 + 11 * q - 5 * q ^ 2) := by
    rw [Matrix.det_fin_three]
    change
      (16 - 2 * (x ^ 2 + y ^ 2)) * (16 - 2 * (x ^ 2 + z ^ 2)) * (16 - 2 * (y ^ 2 + z ^ 2)) -
      (16 - 2 * (x ^ 2 + y ^ 2)) * (-13 * z + 7 * x * y) * (-13 * z + 7 * x * y) -
      (-13 * x + 7 * y * z) * (-13 * x + 7 * y * z) * (16 - 2 * (y ^ 2 + z ^ 2)) +
      (-13 * x + 7 * y * z) * (-13 * z + 7 * x * y) * (-13 * y + 7 * x * z) +
      (-13 * y + 7 * x * z) * (-13 * x + 7 * y * z) * (-13 * z + 7 * x * y) -
      (-13 * y + 7 * x * z) * (16 - 2 * (x ^ 2 + z ^ 2)) * (-13 * y + 7 * x * z) = _
    unfold p q r
    ring
  rw [identity]
  linarith

private theorem second_minor_positive (x y z : ℝ)
    (hx : x ^ 2 ≤ 1) (_hy : y ^ 2 ≤ 1) (hz : z ^ 2 ≤ 1)
    (hδ : 0 < 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2) :
    0 < (16 - 2 * (x ^ 2 + y ^ 2)) * (16 - 2 * (x ^ 2 + z ^ 2)) - (-13 * x + 7 * y * z) ^ 2 := by
  have h1 := mul_nonneg (sub_nonneg.mpr hx) (show 0 ≤ 138 - 4 * x ^ 2 by nlinarith)
  have h2 := mul_nonneg (sq_nonneg x) (show 0 ≤ y ^ 2 + z ^ 2 by positivity)
  have h3 := mul_nonneg (sq_nonneg y) (sub_nonneg.mpr hz)
  nlinarith [sq_nonneg y, sq_nonneg z]

private theorem ternary_psd (a b c d e f : ℝ) (ha : 0 < a)
    (hp : 0 < a * d - b ^ 2)
    (hd : 0 ≤ a * d * f + 2 * b * c * e - a * e ^ 2 - d * c ^ 2 - f * b ^ 2) :
    (!![a, b, c; b, d, e; c, e, f] : Matrix (Fin 3) (Fin 3) ℝ).PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply]
  · intro v
    simp only [star_trivial]
    let u := v 0
    let w := v 1
    let t := v 2
    have h1 := mul_nonneg hp.le (sq_nonneg (a * u + b * w + c * t))
    have h2 := sq_nonneg ((a * d - b ^ 2) * w + (a * e - b * c) * t)
    have h3 := mul_nonneg (mul_nonneg ha.le hd) (sq_nonneg t)
    have hscale : 0 < a * (a * d - b ^ 2) := mul_pos ha hp
    have identity : a * (a * d - b ^ 2) *
        (a * u ^ 2 + d * w ^ 2 + f * t ^ 2 + 2 * b * u * w + 2 * c * u * t + 2 * e * w * t) =
        (a * d - b ^ 2) * (a * u + b * w + c * t) ^ 2 +
        ((a * d - b ^ 2) * w + (a * e - b * c) * t) ^ 2 +
        a * (a * d * f + 2 * b * c * e - a * e ^ 2 - d * c ^ 2 - f * b ^ 2) * t ^ 2 := by ring
    have hform : 0 ≤ a * u ^ 2 + d * w ^ 2 + f * t ^ 2 +
        2 * b * u * w + 2 * c * u * t + 2 * e * w * t :=
      nonneg_of_mul_nonneg_right (by rw [identity]; linarith) hscale
    have eqform : v ⬝ᵥ ((!![a, b, c; b, d, e; c, e, f] :
        Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v) =
        a * u ^ 2 + d * w ^ 2 + f * t ^ 2 +
          2 * b * u * w + 2 * c * u * t + 2 * e * w * t := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
      dsimp only [u, w, t]
      ring
    rw [eqform]
    exact hform

private theorem gram_difference_psd (x y z : ℝ)
    (hx : x ^ 2 ≤ 1) (hy : y ^ 2 ≤ 1) (hz : z ^ 2 ≤ 1)
    (hδ : 0 < 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2) :
    (gramDifference x y z).PosSemidef := by
  apply ternary_psd
  · nlinarith
  · exact second_minor_positive x y z hx hy hz hδ
  · have h := (determinant_positive x y z hx hy hz hδ).le
    rw [Matrix.det_fin_three] at h
    change 0 ≤
      (16 - 2 * (x ^ 2 + y ^ 2)) * (16 - 2 * (x ^ 2 + z ^ 2)) * (16 - 2 * (y ^ 2 + z ^ 2)) -
      (16 - 2 * (x ^ 2 + y ^ 2)) * (-13 * z + 7 * x * y) * (-13 * z + 7 * x * y) -
      (-13 * x + 7 * y * z) * (-13 * x + 7 * y * z) * (16 - 2 * (y ^ 2 + z ^ 2)) +
      (-13 * x + 7 * y * z) * (-13 * z + 7 * x * y) * (-13 * y + 7 * x * z) +
      (-13 * y + 7 * x * z) * (-13 * x + 7 * y * z) * (-13 * z + 7 * x * y) -
      (-13 * y + 7 * x * z) * (16 - 2 * (x ^ 2 + z ^ 2)) * (-13 * y + 7 * x * z) at h
    nlinarith only [h]

private theorem symProd_three (P : Fin 3 → Matrix (Fin 3) (Fin 3) ℝ) :
    symProd P = (1 / 6 : ℝ) •
      (P 2 * P 1 * P 0 + P 1 * P 2 * P 0 + P 2 * P 0 * P 1 +
       P 0 * P 2 * P 1 + P 1 * P 0 * P 2 + P 0 * P 1 * P 2) := by
  have hs01 : Equiv.swap (0 : Fin 3) 1 2 = 2 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hs02 : Equiv.swap (0 : Fin 3) 2 1 = 1 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  simp only [symProd, Finset.univ_perm_fin_succ, Finset.sum_map,
    Fintype.sum_prod_type, Fin.sum_univ_succ]
  norm_num [Nat.factorial, Fintype.sum_unique, List.ofFn_succ, hs01, hs02,
    Equiv.Perm.decomposeFin_symm_apply_zero,
    Equiv.Perm.decomposeFin_symm_apply_succ, mul_assoc]
  <;> (try simp only [mul_assoc, ← smul_add])
  <;> congr 1
  <;> abel

private theorem projection_difference_identity (a : Fin 3 → Fin 3 → ℝ)
    (hu : ∀ i, a i ⬝ᵥ a i = 1) :
    meanProj (fun i => 1 - vecMulVec (a i) (a i)) ^ 3 -
        symProd (fun i => 1 - vecMulVec (a i) (a i)) =
      Matrix.of (fun r c => a c r) *
        ((1 / 54 : ℝ) • gramDifference (a 0 ⬝ᵥ a 1) (a 0 ⬝ᵥ a 2) (a 1 ⬝ᵥ a 2)) *
        (Matrix.of (fun r c => a c r))ᵀ := by
  have h10 : a 1 ⬝ᵥ a 0 = a 0 ⬝ᵥ a 1 := dotProduct_comm _ _
  have h20 : a 2 ⬝ᵥ a 0 = a 0 ⬝ᵥ a 2 := dotProduct_comm _ _
  have h21 : a 2 ⬝ᵥ a 1 = a 1 ⬝ᵥ a 2 := dotProduct_comm _ _
  rw [symProd_three]
  norm_num only [meanProj, Fin.sum_univ_succ, Nat.cast_ofNat,
    show (3 : ℝ)⁻¹ = 1 / 3 by norm_num, Finset.sum_empty, add_zero]
  simp only [pow_succ, pow_zero, mul_one, one_mul, Matrix.add_mul,
    Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
    Matrix.mul_smul, smul_add, smul_sub, Matrix.vecMulVec_mul_vecMulVec,
    Matrix.vecMulVec_smul, hu, smul_smul, one_smul]
  ext r c
  simp [gramDifference, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_succ,
    Matrix.vecMulVec_apply, h10, h20, h21]
  <;> ring

/-- Three scalar coordinate projections satisfy the Loewner AM-GM comparison. -/
theorem result (a : Fin 3 → Fin 3 → ℝ)
    (hu : ∀ i, a i ⬝ᵥ a i = 1) (hli : LinearIndependent ℝ a) :
    (meanProj (fun i => 1 - vecMulVec (a i) (a i)) ^ 3 -
      symProd (fun i => 1 - vecMulVec (a i) (a i))).PosSemidef := by
  let A : Matrix (Fin 3) (Fin 3) ℝ := fun r c => a c r
  let x := a 0 ⬝ᵥ a 1
  let y := a 0 ⬝ᵥ a 2
  let z := a 1 ⬝ᵥ a 2
  have hA : IsUnit A := Matrix.linearIndependent_cols_iff_isUnit.mp hli
  have hgram (i j : Fin 3) : (Aᵀ * A) i j = a i ⬝ᵥ a j := rfl
  have hg : Aᵀ * A = !![1, x, y; x, 1, z; y, z, 1] := by
    ext i j
    fin_cases i <;> fin_cases j
    · exact hu 0
    · rfl
    · rfl
    · exact dotProduct_comm _ _
    · exact hu 1
    · rfl
    · exact dotProduct_comm _ _
    · exact dotProduct_comm _ _
    · exact hu 2
  have hpsd := Matrix.posSemidef_conjTranspose_mul_self A
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, hg] at hpsd
  have hx : x ^ 2 ≤ 1 := by
    have h := hpsd.dotProduct_mulVec_nonneg ![-x, 1, 0]
    norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_succ] at h
    nlinarith
  have hy : y ^ 2 ≤ 1 := by
    have h := hpsd.dotProduct_mulVec_nonneg ![-y, 0, 1]
    norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_succ] at h
    nlinarith
  have hz : z ^ 2 ≤ 1 := by
    have h := hpsd.dotProduct_mulVec_nonneg ![0, -z, 1]
    norm_num [dotProduct, Matrix.mulVec, Fin.sum_univ_succ] at h
    nlinarith
  have hdetA : A.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det A).mp hA).ne_zero
  have hprod : (Aᵀ * A).det = A.det ^ 2 := by
    rw [Matrix.det_mul, Matrix.det_transpose]
    ring
  have hδ : 0 < 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2 := by
    have hc : (Aᵀ * A).det = 1 + 2 * x * y * z - x ^ 2 - y ^ 2 - z ^ 2 := by
      rw [hg, Matrix.det_fin_three]
      change 1 * 1 * 1 - 1 * z * z - x * x * 1 + x * z * y + y * x * z - y * 1 * y = _
      ring
    rw [← hc, hprod]
    exact sq_pos_of_ne_zero hdetA
  have h := (gram_difference_psd x y z hx hy hz hδ).smul
    (show 0 ≤ (1 / 54 : ℝ) by norm_num)
  have hc := h.mul_mul_conjTranspose_same A
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at hc
  rw [projection_difference_identity a hu]
  exact hc

end
end D5.S3.QuadraticForms.CoordinateDescentThree
