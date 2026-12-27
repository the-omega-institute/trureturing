/- GID: D5/S3/Geometry/Rotations/RationalAxisProducts/RotationIsomorphism
   generality: G
   mirror-B: D5/B/S3/Geometry/Rotations/RationalAxisProducts/RotationIsomorphism
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Rational quaternions modulo scalars are isomorphic to the rational rotations of space. -/

/-
admission_basis: escape-witness
imCoord, rotOf, SO3, rot: definitions.  Consumers: Denominators, AxisRotations, SinglePrimeWords,
  MissedRotations.
rot_isomorphism: content.  escape_witness: four explicit quaternions computed from a rotation
  matrix `M` satisfy `N(q) M = N(q) R_q`, and at least one of them is not zero.
Direct frozen dependencies: none.
-/

import D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions
import Batteries.Tactic.OpenPrivate
import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

/-!
# Rational quaternions and rational rotations

A nonzero rational quaternion `q` acts on the pure quaternions by `x ↦ q x q⁻¹`.  Its matrix
`rotOf q` in the basis `i, j, k` is a rational rotation.  The map is trivial exactly on scalars.
Conversely the quaternion is read off from a rotation matrix: one of four explicit candidates, built
from the diagonal and from the antisymmetric part of the matrix, is not zero.
-/

set_option autoImplicit false

namespace D5.S3.Geometry.Rotations.RationalAxisProducts.RotationIsomorphism

open Quaternion Matrix
open ProjectiveQuaternions
open private toQ_eq_zero clsQ_of_ne clsQ_one clsQ_smul clsQ_surjective from
  D5.S3.Geometry.Rotations.RationalAxisProducts.ProjectiveQuaternions

/-! ### The rotation `R_q` -/

/-- The coordinates of a quaternion along `i, j, k`. -/
def imCoord (x : ℍ[ℚ]) : Fin 3 → ℚ := ![x.imI, x.imJ, x.imK]

/-- `R_q`: the matrix, in the basis `i, j, k` of the pure quaternions, of `x ↦ q x q⁻¹`. -/
def rotOf (q : ℍ[ℚ]) : Matrix (Fin 3) (Fin 3) ℚ :=
  Matrix.of fun r s => imCoord (q * axis s * q⁻¹) r

/-- The polynomial matrix `N(q) R_q` in the coordinates `w, x, y, z` of `q`. -/
private def rotPoly {R : Type*} [CommRing R] (w x y z : R) : Matrix (Fin 3) (Fin 3) R :=
  !![w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2, 2 * (x * y - w * z), 2 * (x * z + w * y);
    2 * (x * y + w * z), w ^ 2 - x ^ 2 + y ^ 2 - z ^ 2, 2 * (y * z - w * x);
    2 * (x * z - w * y), 2 * (y * z + w * x), w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2]

private lemma rotPoly_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (w x y z : R)
    (i j : Fin 3) : f (rotPoly w x y z i j) = rotPoly (f w) (f x) (f y) (f z) i j := by
  fin_cases i <;> fin_cases j <;> simp [rotPoly, map_ofNat]

private lemma rotPoly00 {R : Type*} [CommRing R] (w x y z : R) :
    rotPoly w x y z 0 0 = w ^ 2 + x ^ 2 - y ^ 2 - z ^ 2 := rfl

private lemma rotPoly11 {R : Type*} [CommRing R] (w x y z : R) :
    rotPoly w x y z 1 1 = w ^ 2 - x ^ 2 + y ^ 2 - z ^ 2 := rfl

private lemma rotPoly22 {R : Type*} [CommRing R] (w x y z : R) :
    rotPoly w x y z 2 2 = w ^ 2 - x ^ 2 - y ^ 2 + z ^ 2 := rfl

/-- `N(q) R_q` for a rational quaternion. -/
private def rotMat (q : ℍ[ℚ]) : Matrix (Fin 3) (Fin 3) ℚ := rotPoly q.re q.imI q.imJ q.imK

private lemma rotOf_eq (q : ℍ[ℚ]) : rotOf q = (normSq q)⁻¹ • rotMat q := by
  have hinv : q⁻¹ = (normSq q)⁻¹ • star q := rfl
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [rotOf, rotMat, rotPoly, imCoord, axis, hinv, -mul_eq_mul_left_iff] <;> ring

private lemma rotMat_mul (a b : ℍ[ℚ]) : rotMat (a * b) = rotMat a * rotMat b := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [rotMat, rotPoly, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private lemma rotMat_mul_transpose (q : ℍ[ℚ]) :
    rotMat q * (rotMat q)ᵀ = (normSq q ^ 2) • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
  ext r s
  fin_cases r <;> fin_cases s <;>
    simp [rotMat, rotPoly, Matrix.mul_apply, Fin.sum_univ_three, normSq_def'] <;> ring

private lemma det_rotMat (q : ℍ[ℚ]) : (rotMat q).det = normSq q ^ 3 := by
  rw [Matrix.det_fin_three]; simp [rotMat, rotPoly, normSq_def']; ring

private lemma rotMat_smul (c : ℚ) (q : ℍ[ℚ]) : rotMat (c • q) = c ^ 2 • rotMat q := by
  ext r s
  fin_cases r <;> fin_cases s <;> simp [rotMat, rotPoly] <;> ring

private lemma rotOf_mul (a b : ℍ[ℚ]) : rotOf (a * b) = rotOf a * rotOf b := by
  rw [rotOf_eq, rotOf_eq, rotOf_eq, rotMat_mul, map_mul, mul_inv, Matrix.smul_mul,
    Matrix.mul_smul, smul_smul]

private lemma rotOf_smul {c : ℚ} (hc : c ≠ 0) (q : ℍ[ℚ]) : rotOf (c • q) = rotOf q := by
  rw [rotOf_eq, rotOf_eq, rotMat_smul, normSq_smul, smul_smul]
  congr 1
  rw [mul_inv, mul_comm (c ^ 2)⁻¹ (normSq q)⁻¹, mul_assoc, inv_mul_cancel₀ (pow_ne_zero 2 hc),
    mul_one]

private lemma rotOf_one : rotOf 1 = 1 := by
  rw [rotOf_eq]; ext r s; fin_cases r <;> fin_cases s <;> simp [rotMat, rotPoly]

/-! ### The isomorphism with `SO(3, ℚ)` -/

/-- The group `SO(3, ℚ)` of rational rotation matrices. -/
abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℚ

private lemma rotOf_mem {q : ℍ[ℚ]} (hq : q ≠ 0) : rotOf q ∈ SO3 := by
  have hN : normSq q ≠ 0 := normSq_ne_zero.mpr hq
  rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff, rotOf_eq]
  constructor
  · rw [Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, rotMat_mul_transpose,
      smul_smul, smul_smul, show (normSq q)⁻¹ * (normSq q)⁻¹ * normSq q ^ 2 = 1 by field_simp,
      one_smul]
  · rw [Matrix.det_smul, det_rotMat, Fintype.card_fin, ← mul_pow, inv_mul_cancel₀ hN, one_pow]

/-- `u ↦ R_u` on the units of `ℍ(ℚ)`. -/
private noncomputable def rotUnits : ℍ[ℚ]ˣ →* SO3 where
  toFun u := ⟨rotOf u, rotOf_mem u.ne_zero⟩
  map_one' := Subtype.ext (show rotOf ((1 : ℍ[ℚ]ˣ) : ℍ[ℚ]) = 1 by
    rw [Units.val_one]; exact rotOf_one)
  map_mul' u v := Subtype.ext (show rotOf ((u * v : ℍ[ℚ]ˣ) : ℍ[ℚ]) = rotOf u * rotOf v by
    rw [Units.val_mul]; exact rotOf_mul _ _)

private lemma scalars_le_ker : scalars ≤ rotUnits.ker := by
  rintro _ ⟨c, rfl⟩
  rw [MonoidHom.mem_ker]
  refine Subtype.ext (show rotOf (algebraMap ℚ ℍ[ℚ] (c : ℚ)) = 1 from ?_)
  rw [Algebra.algebraMap_eq_smul_one, rotOf_smul c.ne_zero, rotOf_one]

/-- The homomorphism `[q] ↦ R_q` from quaternion classes to rational rotations. -/
noncomputable def rot : ProjQuat →* SO3 := QuotientGroup.lift scalars rotUnits scalars_le_ker

private lemma rot_clsQ {q : ℍ[ℚ]} (hq : q ≠ 0) :
    ((rot (clsQ q) : SO3) : Matrix (Fin 3) (Fin 3) ℚ) = rotOf q := by
  rw [clsQ_of_ne hq]; rfl

private lemma rot_cls {q : ℍ[ℤ]} (hq : q ≠ 0) :
    ((rot (cls q) : SO3) : Matrix (Fin 3) (Fin 3) ℚ) = rotOf (toQ q) :=
  rot_clsQ (toQ_eq_zero.not.mpr hq)

/-- `[q] ↦ R_q` is injective. -/
private theorem rot_injective : Function.Injective rot := by
  rw [injective_iff_map_eq_one]
  intro x hx
  obtain ⟨q, hq, rfl⟩ := clsQ_surjective x
  have h1 : rotOf q = 1 := by rw [← rot_clsQ hq, hx]; rfl
  have hN : normSq q ≠ 0 := normSq_ne_zero.mpr hq
  have hM : rotMat q = normSq q • (1 : Matrix (Fin 3) (Fin 3) ℚ) := by
    rw [rotOf_eq] at h1
    calc rotMat q = normSq q • ((normSq q)⁻¹ • rotMat q) := by
          rw [smul_smul, mul_inv_cancel₀ hN, one_smul]
      _ = normSq q • 1 := by rw [h1]
  have e0 : rotMat q 0 0 = normSq q := by simpa using congrFun (congrFun hM 0) 0
  have e1 : rotMat q 1 1 = normSq q := by simpa using congrFun (congrFun hM 1) 1
  rw [rotMat, rotPoly00, normSq_def'] at e0
  rw [rotMat, rotPoly11, normSq_def'] at e1
  have hJ : q.imJ ^ 2 = 0 := by nlinarith [sq_nonneg q.imJ, sq_nonneg q.imK]
  have hK : q.imK ^ 2 = 0 := by nlinarith [sq_nonneg q.imJ, sq_nonneg q.imK]
  have hI : q.imI ^ 2 = 0 := by nlinarith [sq_nonneg q.imI, sq_nonneg q.imK]
  have hI' := pow_eq_zero_iff two_ne_zero |>.mp hI
  have hJ' := pow_eq_zero_iff two_ne_zero |>.mp hJ
  have hK' := pow_eq_zero_iff two_ne_zero |>.mp hK
  have hre : q.re ≠ 0 := by
    intro h0; apply hq; ext <;> simp [h0, hI', hJ', hK']
  have hq' : q = q.re • (1 : ℍ[ℚ]) := by ext <;> simp [hI', hJ', hK']
  rw [hq', clsQ_smul hre, clsQ_one]

section Cand

variable (M : Matrix (Fin 3) (Fin 3) ℚ)
  (hT00 : M 0 0 * M 0 0 + M 1 0 * M 1 0 + M 2 0 * M 2 0 = 1)
  (hT01 : M 0 0 * M 0 1 + M 1 0 * M 1 1 + M 2 0 * M 2 1 = 0)
  (hT02 : M 0 0 * M 0 2 + M 1 0 * M 1 2 + M 2 0 * M 2 2 = 0)
  (hT11 : M 0 1 * M 0 1 + M 1 1 * M 1 1 + M 2 1 * M 2 1 = 1)
  (hT12 : M 0 1 * M 0 2 + M 1 1 * M 1 2 + M 2 1 * M 2 2 = 0)
  (hT22 : M 0 2 * M 0 2 + M 1 2 * M 1 2 + M 2 2 * M 2 2 = 1)
  (hR00 : M 0 0 * M 0 0 + M 0 1 * M 0 1 + M 0 2 * M 0 2 = 1)
  (hR01 : M 0 0 * M 1 0 + M 0 1 * M 1 1 + M 0 2 * M 1 2 = 0)
  (hR02 : M 0 0 * M 2 0 + M 0 1 * M 2 1 + M 0 2 * M 2 2 = 0)
  (hR11 : M 1 0 * M 1 0 + M 1 1 * M 1 1 + M 1 2 * M 1 2 = 1)
  (hR12 : M 1 0 * M 2 0 + M 1 1 * M 2 1 + M 1 2 * M 2 2 = 0)
  (hdet : M 0 0 * M 1 1 * M 2 2 - M 0 0 * M 1 2 * M 2 1 - M 0 1 * M 1 0 * M 2 2 +
    M 0 1 * M 1 2 * M 2 0 + M 0 2 * M 1 0 * M 2 1 - M 0 2 * M 1 1 * M 2 0 = 1)

include hT00 hT01 hT02 hT11 hT12 hT22 hR00 hR01 hR02 hR11 hR12 hdet

/-- The four candidate preimages `q` of an orthogonal matrix `M` of determinant `1` satisfy
`N(q) M = N(q) R_q`. -/
private lemma cand_spec :
    rotMat (⟨1 + M 0 0 + M 1 1 + M 2 2, M 2 1 - M 1 2, M 0 2 - M 2 0, M 1 0 - M 0 1⟩ : ℍ[ℚ]) =
      normSq (⟨1 + M 0 0 + M 1 1 + M 2 2, M 2 1 - M 1 2, M 0 2 - M 2 0, M 1 0 - M 0 1⟩ : ℍ[ℚ]) • M ∧
    rotMat (⟨M 2 1 - M 1 2, 1 + M 0 0 - M 1 1 - M 2 2, M 0 1 + M 1 0, M 0 2 + M 2 0⟩ : ℍ[ℚ]) =
      normSq (⟨M 2 1 - M 1 2, 1 + M 0 0 - M 1 1 - M 2 2, M 0 1 + M 1 0, M 0 2 + M 2 0⟩ : ℍ[ℚ]) • M ∧
    rotMat (⟨M 0 2 - M 2 0, M 0 1 + M 1 0, 1 - M 0 0 + M 1 1 - M 2 2, M 1 2 + M 2 1⟩ : ℍ[ℚ]) =
      normSq (⟨M 0 2 - M 2 0, M 0 1 + M 1 0, 1 - M 0 0 + M 1 1 - M 2 2, M 1 2 + M 2 1⟩ : ℍ[ℚ]) • M ∧
    rotMat (⟨M 1 0 - M 0 1, M 0 2 + M 2 0, M 1 2 + M 2 1, 1 - M 0 0 - M 1 1 + M 2 2⟩ : ℍ[ℚ]) =
      normSq (⟨M 1 0 - M 0 1, M 0 2 + M 2 0, M 1 2 + M 2 1, 1 - M 0 0 - M 1 1 + M 2 2⟩ :
      ℍ[ℚ]) • M := by
  have c00 : M 0 0 = M 1 1 * M 2 2 - M 1 2 * M 2 1 := by
    linear_combination (-(M 0 0)) * hdet + (M 1 1*M 2 2 - M 1 2*M 2 1) * hT00 +
      (-M 1 0*M 2 2 + M 1 2*M 2 0) * hT01 + (M 1 0*M 2 1 - M 1 1*M 2 0) * hT02
  have c01 : M 0 1 = M 1 2 * M 2 0 - M 1 0 * M 2 2 := by
    linear_combination (-(M 0 1)) * hdet + (M 1 1*M 2 2 - M 1 2*M 2 1) * hT01 +
      (-M 1 0*M 2 2 + M 1 2*M 2 0) * hT11 + (M 1 0*M 2 1 - M 1 1*M 2 0) * hT12
  have c02 : M 0 2 = M 1 0 * M 2 1 - M 1 1 * M 2 0 := by
    linear_combination (-(M 0 2)) * hdet + (M 1 1*M 2 2 - M 1 2*M 2 1) * hT02 +
      (-M 1 0*M 2 2 + M 1 2*M 2 0) * hT12 + (M 1 0*M 2 1 - M 1 1*M 2 0) * hT22
  have c10 : M 1 0 = M 0 2 * M 2 1 - M 0 1 * M 2 2 := by
    linear_combination (-(M 1 0)) * hdet + (-M 0 1*M 2 2 + M 0 2*M 2 1) * hT00 +
      (M 0 0*M 2 2 - M 0 2*M 2 0) * hT01 + (-M 0 0*M 2 1 + M 0 1*M 2 0) * hT02
  have c11 : M 1 1 = M 0 0 * M 2 2 - M 0 2 * M 2 0 := by
    linear_combination (-(M 1 1)) * hdet + (-M 0 1*M 2 2 + M 0 2*M 2 1) * hT01 +
      (M 0 0*M 2 2 - M 0 2*M 2 0) * hT11 + (-M 0 0*M 2 1 + M 0 1*M 2 0) * hT12
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [normSq_def']
    ext i j
    fin_cases i <;> fin_cases j
    · simp [rotMat, rotPoly]
      linear_combination (-M 0 0 - 2*M 1 1 - 2*M 2 2 - 1) * hT00 + (2*M 1 0) * hT01 +
        (2*M 2 0) * hT02 + (1 - M 0 0) * hT11 + (1 - M 0 0) * hT22 + (-2) * hR00 +
        (2*M 0 0 - 2) * c00 + (2*M 1 0) * c01 + (2*M 2 0) * c02
    · simp [rotMat, rotPoly]
      linear_combination (-M 0 1) * hT00 + (-2*M 1 1 - 2*M 2 2 - 2) * hT01 +
        (-M 0 1 + 2*M 1 0) * hT11 + (2*M 2 0) * hT12 + (-M 0 1) * hT22 + (-2) * hR01 +
        (2*M 0 1) * c00 + (2*M 1 1 - 2) * c01 + (2*M 2 1) * c02
    · simp [rotMat, rotPoly]
      linear_combination (-M 0 2) * hT00 + (-2*M 1 1 - 2*M 2 2 - 2) * hT02 + (-M 0 2) * hT11 +
        (2*M 1 0) * hT12 + (-M 0 2 + 2*M 2 0) * hT22 + (2*M 0 2 - 2*M 2 0) * c00 +
        (2*M 1 2 - 2*M 2 1) * c01 + (-2) * c02
    · simp [rotMat, rotPoly]
      linear_combination (-M 1 0) * hT00 + (-2*M 1 1 - 2) * hT01 + (-2*M 1 2) * hT02 +
        (M 1 0) * hT11 + (2*M 0 2) * hT12 + (-2*M 0 1 + M 1 0) * hT22 + (-2*M 1 0) * hR00 +
        (2*M 0 0 - 2*M 1 1 - 2*M 2 2 - 2) * hR01 + (2*M 0 1) * hR11 + (2*M 0 2) * hR12 +
        (2*M 1 0) * c00 + (-2*M 2 2 - 2) * c01 + (2*M 2 1) * c02 + (2*M 1 1 + 2*M 2 2) * c10
    · simp [rotMat, rotPoly]
      linear_combination (M 1 1 - 2*M 2 2 + 1) * hT00 + (-2*M 1 0) * hT01 +
        (-2*M 0 2 + 2*M 2 0) * hT02 + (-M 1 1 - 2*M 2 2 - 1) * hT11 + (-2*M 1 2 + 2*M 2 1) * hT12 +
        (2*M 0 0 + M 1 1 + 1) * hT22 + (-2*M 1 1 + 2*M 2 2) * hR00 + (2*M 0 1 + 2*M 1 0) * hR01 +
        (-2*M 0 2) * hR02 + (-2*M 0 0 - 2) * hR11 + (2*M 2 2 + 2) * c00 + (2*M 1 0) * c01 +
        (-2*M 2 0) * c02 + (2*M 1 1 + 2*M 2 2) * c11
    · simp [rotMat, rotPoly]
      linear_combination (M 1 2 + 2*M 2 1) * hT00 + (-2*M 2 0) * hT01 +
        (2*M 0 1 - 2*M 1 0) * hT02 + (M 1 2) * hT11 + (-2*M 0 0 - 2*M 1 1 - 2*M 2 2 - 2) * hT12 +
        (-M 1 2 + 2*M 2 1) * hT22 + (-2*M 1 2 - 2*M 2 1) * hR00 + (2*M 0 2) * hR01 +
        (2*M 0 1) * hR02 + (-2*M 2 1) * c00 + (2*M 2 0) * c01 + (2*M 1 0) * c02 +
        (-2*M 2 0) * c10 + (2*M 1 2 - 2*M 2 1) * c11
    · simp [rotMat, rotPoly]
      linear_combination (2*M 0 2 - M 2 0) * hT00 + (-2*M 2 1) * hT01 +
        (-2*M 0 0 - 2*M 2 2) * hT02 + (2*M 0 2 + M 2 0) * hT11 + (-2*M 0 1) * hT12 +
        (M 2 0) * hT22 + (-2*M 2 0) * hR00 + (2*M 1 2) * hR01 + (2*M 0 0 - 2*M 1 1 - 2) * hR02 +
        (-2*M 0 2) * hR11 + (2*M 0 1) * hR12 + (-2*M 0 2 + 2*M 2 0) * c00 + (2*M 1 2) * c01 +
        (-2*M 1 1) * c02 + (-2*M 1 2 + 2*M 2 1) * c10
    · simp [rotMat, rotPoly]
      linear_combination (2*M 1 2 + M 2 1) * hT00 + (-2*M 2 0) * hT01 + (-2*M 1 0) * hT02 +
        (2*M 1 2 - M 2 1) * hT11 + (-2*M 1 1 - 2*M 2 2) * hT12 + (M 2 1) * hT22 +
        (-2*M 1 2 - 2*M 2 1) * hR00 + (2*M 0 2) * hR01 + (2*M 0 1 + 2*M 1 0) * hR02 +
        (-2*M 0 0 - 2) * hR12 + (-2*M 1 2) * c00 + (-2*M 0 2 + 2*M 2 0) * c01 + (2*M 1 0) * c02 +
        (-2*M 1 2 + 2*M 2 1) * c11
    · simp [rotMat, rotPoly]
      linear_combination (-2*M 1 1 + M 2 2 - 1) * hT00 + (2*M 1 0) * hT01 + (-2*M 2 0) * hT02 +
        (M 2 2 - 1) * hT11 + (2*M 1 2 - 2*M 2 1) * hT12 + (-2*M 1 1 - M 2 2 - 1) * hT22 +
        (2*M 1 1 - 2*M 2 2 + 2) * hR00 + (-2*M 0 1) * hR01 + (2*M 0 2) * hR02 +
        (2*M 1 1 + 2) * c00 + (-2*M 1 0) * c01 + (-2*M 0 2 + 2*M 2 0) * c02 + (2*M 1 0) * c10 +
        (2*M 1 1 + 2*M 2 2) * c11
  · rw [normSq_def']
    ext i j
    fin_cases i <;> fin_cases j
    · simp [rotMat, rotPoly]
      linear_combination (-M 0 0 + 2*M 1 1 + 2*M 2 2 - 1) * hT00 + (-2*M 1 0) * hT01 +
        (-2*M 2 0) * hT02 + (1 - M 0 0) * hT11 + (1 - M 0 0) * hT22 + (-2) * hR00 +
        (2*M 0 0 - 2) * c00 + (-2*M 1 0) * c01 + (-2*M 2 0) * c02
    · simp [rotMat, rotPoly]
      linear_combination (-M 0 1) * hT00 + (2*M 1 1 + 2*M 2 2 - 2) * hT01 +
        (-M 0 1 - 2*M 1 0) * hT11 + (-2*M 2 0) * hT12 + (-M 0 1) * hT22 + (2) * hR01 +
        (2*M 0 1) * c00 + (-2*M 1 1 - 2) * c01 + (-2*M 2 1) * c02
    · simp [rotMat, rotPoly]
      linear_combination (-M 0 2) * hT00 + (2*M 1 1 + 2*M 2 2 - 2) * hT02 + (-M 0 2) * hT11 +
        (-2*M 1 0) * hT12 + (-M 0 2 - 2*M 2 0) * hT22 + (2*M 0 2 + 2*M 2 0) * c00 +
        (-2*M 1 2 + 2*M 2 1) * c01 + (-2) * c02
    · simp [rotMat, rotPoly]
      linear_combination (-M 1 0) * hT00 + (2 - 2*M 1 1) * hT01 + (-2*M 1 2) * hT02 +
        (M 1 0) * hT11 + (-2*M 0 2) * hT12 + (2*M 0 1 + M 1 0) * hT22 + (-2*M 1 0) * hR00 +
        (2*M 0 0 + 2*M 1 1 + 2*M 2 2 - 2) * hR01 + (-2*M 0 1) * hR11 + (-2*M 0 2) * hR12 +
        (2*M 1 0) * c00 + (2 - 2*M 2 2) * c01 + (2*M 2 1) * c02 + (-2*M 1 1 - 2*M 2 2) * c10
    · simp [rotMat, rotPoly]
      linear_combination (M 1 1 - 2*M 2 2 - 1) * hT00 + (-2*M 1 0) * hT01 +
        (2*M 0 2 + 2*M 2 0) * hT02 + (-M 1 1 - 2*M 2 2 + 1) * hT11 + (-2*M 1 2 + 2*M 2 1) * hT12 +
        (-2*M 0 0 + M 1 1 - 1) * hT22 + (-2*M 1 1 + 2*M 2 2) * hR00 + (2*M 0 1 - 2*M 1 0) * hR01 +
        (-2*M 0 2) * hR02 + (2*M 0 0 + 2) * hR11 + (2*M 2 2 - 2) * c00 + (2*M 1 0) * c01 +
        (-2*M 2 0) * c02 + (-2*M 1 1 - 2*M 2 2) * c11
    · simp [rotMat, rotPoly]
      linear_combination (M 1 2 + 2*M 2 1) * hT00 + (-2*M 2 0) * hT01 +
        (-2*M 0 1 - 2*M 1 0) * hT02 + (M 1 2) * hT11 + (2*M 0 0 - 2*M 1 1 - 2*M 2 2 + 2) * hT12 +
        (-M 1 2 + 2*M 2 1) * hT22 + (-2*M 1 2 - 2*M 2 1) * hR00 + (2*M 0 2) * hR01 +
        (2*M 0 1) * hR02 + (-2*M 2 1) * c00 + (2*M 2 0) * c01 + (2*M 1 0) * c02 + (2*M 2 0) * c10 +
        (-2*M 1 2 + 2*M 2 1) * c11
    · simp [rotMat, rotPoly]
      linear_combination (-2*M 0 2 - M 2 0) * hT00 + (-2*M 2 1) * hT01 +
        (2*M 0 0 - 2*M 2 2) * hT02 + (-2*M 0 2 + M 2 0) * hT11 + (2*M 0 1) * hT12 +
        (M 2 0) * hT22 + (-2*M 2 0) * hR00 + (-2*M 1 2) * hR01 + (2*M 0 0 + 2*M 1 1 - 2) * hR02 +
        (2*M 0 2) * hR11 + (-2*M 0 1) * hR12 + (2*M 0 2 + 2*M 2 0) * c00 + (2*M 1 2) * c01 +
        (-2*M 1 1) * c02 + (2*M 1 2 - 2*M 2 1) * c10
    · simp [rotMat, rotPoly]
      linear_combination (2*M 1 2 + M 2 1) * hT00 + (-2*M 2 0) * hT01 + (-2*M 1 0) * hT02 +
        (2*M 1 2 - M 2 1) * hT11 + (-2*M 1 1 - 2*M 2 2) * hT12 + (M 2 1) * hT22 +
        (-2*M 1 2 - 2*M 2 1) * hR00 + (2*M 0 2) * hR01 + (2*M 0 1 - 2*M 1 0) * hR02 +
        (2*M 0 0 + 2) * hR12 + (-2*M 1 2) * c00 + (2*M 0 2 + 2*M 2 0) * c01 + (2*M 1 0) * c02 +
        (2*M 1 2 - 2*M 2 1) * c11
    · simp [rotMat, rotPoly]
      linear_combination (-2*M 1 1 + M 2 2 + 1) * hT00 + (2*M 1 0) * hT01 + (-2*M 2 0) * hT02 +
        (M 2 2 + 1) * hT11 + (2*M 1 2 - 2*M 2 1) * hT12 + (-2*M 1 1 - M 2 2 + 1) * hT22 +
        (2*M 1 1 - 2*M 2 2 - 2) * hR00 + (-2*M 0 1) * hR01 + (2*M 0 2) * hR02 +
        (2*M 1 1 - 2) * c00 + (-2*M 1 0) * c01 + (2*M 0 2 + 2*M 2 0) * c02 + (-2*M 1 0) * c10 +
        (-2*M 1 1 - 2*M 2 2) * c11
  · rw [normSq_def']
    ext i j
    fin_cases i <;> fin_cases j
    · simp [rotMat, rotPoly]
      linear_combination (-M 0 0 + 2*M 1 1 - 2*M 2 2 + 1) * hT00 + (-2*M 1 0) * hT01 +
        (2*M 2 0) * hT02 + (-M 0 0 - 1) * hT11 + (-M 0 0 - 1) * hT22 + (2) * hR00 +
        (-2*M 0 0 - 2) * c00 + (2*M 1 0) * c01 + (-2*M 2 0) * c02
    · simp [rotMat, rotPoly]
      linear_combination (-M 0 1) * hT00 + (2*M 1 1 - 2*M 2 2 + 2) * hT01 +
        (-M 0 1 - 2*M 1 0) * hT11 + (2*M 2 0) * hT12 + (-M 0 1) * hT22 + (-2) * hR01 +
        (-2*M 0 1) * c00 + (2*M 1 1 - 2) * c01 + (-2*M 2 1) * c02
    · simp [rotMat, rotPoly]
      linear_combination (-M 0 2) * hT00 + (2*M 1 1 - 2*M 2 2 + 2) * hT02 + (-M 0 2) * hT11 +
        (-2*M 1 0) * hT12 + (-M 0 2 + 2*M 2 0) * hT22 + (-2*M 0 2 + 2*M 2 0) * c00 +
        (2*M 1 2 + 2*M 2 1) * c01 + (-2) * c02
    · simp [rotMat, rotPoly]
      linear_combination (-M 1 0) * hT00 + (-2*M 1 1 - 2) * hT01 + (-2*M 1 2) * hT02 +
        (M 1 0) * hT11 + (-2*M 0 2) * hT12 + (2*M 0 1 + M 1 0) * hT22 + (-2*M 1 0) * hR00 +
        (2*M 0 0 + 2*M 1 1 - 2*M 2 2 + 2) * hR01 + (-2*M 0 1) * hR11 + (2*M 0 2) * hR12 +
        (-2*M 1 0) * c00 + (2 - 2*M 2 2) * c01 + (2*M 2 1) * c02 + (2*M 1 1 - 2*M 2 2) * c10
    · simp [rotMat, rotPoly]
      linear_combination (M 1 1 + 2*M 2 2 + 1) * hT00 + (-2*M 1 0) * hT01 +
        (2*M 0 2 - 2*M 2 0) * hT02 + (-M 1 1 + 2*M 2 2 - 1) * hT11 + (-2*M 1 2 - 2*M 2 1) * hT12 +
        (-2*M 0 0 + M 1 1 + 1) * hT22 + (-2*M 1 1 - 2*M 2 2) * hR00 + (2*M 0 1 - 2*M 1 0) * hR01 +
        (2*M 0 2) * hR02 + (2*M 0 0 - 2) * hR11 + (2*M 2 2 - 2) * c00 + (-2*M 1 0) * c01 +
        (-2*M 2 0) * c02 + (2*M 1 1 - 2*M 2 2) * c11
    · simp [rotMat, rotPoly]
      linear_combination (M 1 2 - 2*M 2 1) * hT00 + (2*M 2 0) * hT01 +
        (-2*M 0 1 - 2*M 1 0) * hT02 + (M 1 2) * hT11 + (2*M 0 0 - 2*M 1 1 + 2*M 2 2 - 2) * hT12 +
        (-M 1 2 - 2*M 2 1) * hT22 + (-2*M 1 2 + 2*M 2 1) * hR00 + (2*M 0 2) * hR01 +
        (-2*M 0 1) * hR02 + (-2*M 2 1) * c00 + (2*M 2 0) * c01 + (-2*M 1 0) * c02 +
        (2*M 2 0) * c10 + (2*M 1 2 + 2*M 2 1) * c11
    · simp [rotMat, rotPoly]
      linear_combination (2*M 0 2 - M 2 0) * hT00 + (-2*M 2 1) * hT01 +
        (-2*M 0 0 - 2*M 2 2) * hT02 + (2*M 0 2 + M 2 0) * hT11 + (-2*M 0 1) * hT12 +
        (M 2 0) * hT22 + (-2*M 2 0) * hR00 + (2*M 1 2) * hR01 + (2*M 0 0 + 2*M 1 1 + 2) * hR02 +
        (-2*M 0 2) * hR11 + (-2*M 0 1) * hR12 + (2*M 0 2 - 2*M 2 0) * c00 + (2*M 1 2) * c01 +
        (-2*M 1 1) * c02 + (2*M 1 2 + 2*M 2 1) * c10
    · simp [rotMat, rotPoly]
      linear_combination (-2*M 1 2 + M 2 1) * hT00 + (-2*M 2 0) * hT01 + (2*M 1 0) * hT02 +
        (-2*M 1 2 - M 2 1) * hT11 + (2*M 1 1 - 2*M 2 2) * hT12 + (M 2 1) * hT22 +
        (2*M 1 2 - 2*M 2 1) * hR00 + (-2*M 0 2) * hR01 + (2*M 0 1 - 2*M 1 0) * hR02 +
        (2*M 0 0 - 2) * hR12 + (-2*M 1 2) * c00 + (2*M 0 2 - 2*M 2 0) * c01 + (2*M 1 0) * c02 +
        (2*M 1 2 + 2*M 2 1) * c11
    · simp [rotMat, rotPoly]
      linear_combination (2*M 1 1 + M 2 2 + 1) * hT00 + (-2*M 1 0) * hT01 + (-2*M 2 0) * hT02 +
        (M 2 2 + 1) * hT11 + (-2*M 1 2 - 2*M 2 1) * hT12 + (2*M 1 1 - M 2 2 + 1) * hT22 +
        (-2*M 1 1 - 2*M 2 2 - 2) * hR00 + (2*M 0 1) * hR01 + (2*M 0 2) * hR02 +
        (2*M 1 1 + 2) * c00 + (-2*M 1 0) * c01 + (2*M 0 2 - 2*M 2 0) * c02 + (-2*M 1 0) * c10 +
        (-2*M 1 1 + 2*M 2 2) * c11
  · rw [normSq_def']
    ext i j
    fin_cases i <;> fin_cases j
    · simp [rotMat, rotPoly]
      linear_combination (-M 0 0 - 2*M 1 1 + 2*M 2 2 + 1) * hT00 + (2*M 1 0) * hT01 +
        (-2*M 2 0) * hT02 + (-M 0 0 - 1) * hT11 + (-M 0 0 - 1) * hT22 + (2) * hR00 +
        (-2*M 0 0 - 2) * c00 + (-2*M 1 0) * c01 + (2*M 2 0) * c02
    · simp [rotMat, rotPoly]
      linear_combination (-M 0 1) * hT00 + (-2*M 1 1 + 2*M 2 2 + 2) * hT01 +
        (-M 0 1 + 2*M 1 0) * hT11 + (-2*M 2 0) * hT12 + (-M 0 1) * hT22 + (2) * hR01 +
        (-2*M 0 1) * c00 + (-2*M 1 1 - 2) * c01 + (2*M 2 1) * c02
    · simp [rotMat, rotPoly]
      linear_combination (-M 0 2) * hT00 + (-2*M 1 1 + 2*M 2 2 + 2) * hT02 + (-M 0 2) * hT11 +
        (2*M 1 0) * hT12 + (-M 0 2 - 2*M 2 0) * hT22 + (-2*M 0 2 - 2*M 2 0) * c00 +
        (-2*M 1 2 - 2*M 2 1) * c01 + (-2) * c02
    · simp [rotMat, rotPoly]
      linear_combination (-M 1 0) * hT00 + (2 - 2*M 1 1) * hT01 + (-2*M 1 2) * hT02 +
        (M 1 0) * hT11 + (2*M 0 2) * hT12 + (-2*M 0 1 + M 1 0) * hT22 + (-2*M 1 0) * hR00 +
        (2*M 0 0 - 2*M 1 1 + 2*M 2 2 + 2) * hR01 + (2*M 0 1) * hR11 + (-2*M 0 2) * hR12 +
        (-2*M 1 0) * c00 + (-2*M 2 2 - 2) * c01 + (2*M 2 1) * c02 + (-2*M 1 1 + 2*M 2 2) * c10
    · simp [rotMat, rotPoly]
      linear_combination (M 1 1 + 2*M 2 2 - 1) * hT00 + (-2*M 1 0) * hT01 +
        (-2*M 0 2 - 2*M 2 0) * hT02 + (-M 1 1 + 2*M 2 2 + 1) * hT11 + (-2*M 1 2 - 2*M 2 1) * hT12 +
        (2*M 0 0 + M 1 1 - 1) * hT22 + (-2*M 1 1 - 2*M 2 2) * hR00 + (2*M 0 1 + 2*M 1 0) * hR01 +
        (2*M 0 2) * hR02 + (2 - 2*M 0 0) * hR11 + (2*M 2 2 + 2) * c00 + (-2*M 1 0) * c01 +
        (-2*M 2 0) * c02 + (-2*M 1 1 + 2*M 2 2) * c11
    · simp [rotMat, rotPoly]
      linear_combination (M 1 2 - 2*M 2 1) * hT00 + (2*M 2 0) * hT01 + (2*M 0 1 - 2*M 1 0) * hT02 +
        (M 1 2) * hT11 + (-2*M 0 0 - 2*M 1 1 + 2*M 2 2 + 2) * hT12 + (-M 1 2 - 2*M 2 1) * hT22 +
        (-2*M 1 2 + 2*M 2 1) * hR00 + (2*M 0 2) * hR01 + (-2*M 0 1) * hR02 + (-2*M 2 1) * c00 +
        (2*M 2 0) * c01 + (-2*M 1 0) * c02 + (-2*M 2 0) * c10 + (-2*M 1 2 - 2*M 2 1) * c11
    · simp [rotMat, rotPoly]
      linear_combination (-2*M 0 2 - M 2 0) * hT00 + (-2*M 2 1) * hT01 +
        (2*M 0 0 - 2*M 2 2) * hT02 + (-2*M 0 2 + M 2 0) * hT11 + (2*M 0 1) * hT12 +
        (M 2 0) * hT22 + (-2*M 2 0) * hR00 + (-2*M 1 2) * hR01 + (2*M 0 0 - 2*M 1 1 + 2) * hR02 +
        (2*M 0 2) * hR11 + (2*M 0 1) * hR12 + (-2*M 0 2 - 2*M 2 0) * c00 + (2*M 1 2) * c01 +
        (-2*M 1 1) * c02 + (-2*M 1 2 - 2*M 2 1) * c10
    · simp [rotMat, rotPoly]
      linear_combination (-2*M 1 2 + M 2 1) * hT00 + (-2*M 2 0) * hT01 + (2*M 1 0) * hT02 +
        (-2*M 1 2 - M 2 1) * hT11 + (2*M 1 1 - 2*M 2 2) * hT12 + (M 2 1) * hT22 +
        (2*M 1 2 - 2*M 2 1) * hR00 + (-2*M 0 2) * hR01 + (2*M 0 1 + 2*M 1 0) * hR02 +
        (2 - 2*M 0 0) * hR12 + (-2*M 1 2) * c00 + (-2*M 0 2 - 2*M 2 0) * c01 + (2*M 1 0) * c02 +
        (-2*M 1 2 - 2*M 2 1) * c11
    · simp [rotMat, rotPoly]
      linear_combination (2*M 1 1 + M 2 2 - 1) * hT00 + (-2*M 1 0) * hT01 + (-2*M 2 0) * hT02 +
        (M 2 2 - 1) * hT11 + (-2*M 1 2 - 2*M 2 1) * hT12 + (2*M 1 1 - M 2 2 - 1) * hT22 +
        (-2*M 1 1 - 2*M 2 2 + 2) * hR00 + (2*M 0 1) * hR01 + (2*M 0 2) * hR02 +
        (2*M 1 1 - 2) * c00 + (-2*M 1 0) * c01 + (-2*M 0 2 - 2*M 2 0) * c02 + (2*M 1 0) * c10 +
        (2*M 1 1 - 2*M 2 2) * c11

end Cand

/-- `[q] ↦ R_q` is surjective: every rational rotation is some `R_q`. -/
private theorem rot_surjective : Function.Surjective rot := by
  rintro ⟨M, hM⟩
  have hO := Matrix.mem_specialOrthogonalGroup_iff.mp hM
  have hRR : M * Mᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℚ).mp hO.1
  have hTT : Mᵀ * M = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℚ).mp hO.1
  have hdet := hO.2
  rw [Matrix.det_fin_three] at hdet
  have hT : ∀ k l : Fin 3, M 0 k * M 0 l + M 1 k * M 1 l + M 2 k * M 2 l =
      (1 : Matrix (Fin 3) (Fin 3) ℚ) k l := fun k l => by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hTT k) l
  have hR : ∀ k l : Fin 3, M k 0 * M l 0 + M k 1 * M l 1 + M k 2 * M l 2 =
      (1 : Matrix (Fin 3) (Fin 3) ℚ) k l := fun k l => by
    simpa [Matrix.mul_apply, Fin.sum_univ_three] using congrFun (congrFun hRR k) l
  have hspec := cand_spec M (by simpa using hT 0 0) (by simpa using hT 0 1) (by simpa using hT 0 2)
    (by simpa using hT 1 1) (by simpa using hT 1 2) (by simpa using hT 2 2)
    (by simpa using hR 0 0) (by simpa using hR 0 1) (by simpa using hR 0 2)
    (by simpa using hR 1 1) (by simpa using hR 1 2) hdet
  have key : ∀ q : ℍ[ℚ], q ≠ 0 → rotMat q = normSq q • M → ∃ x : ProjQuat, rot x = ⟨M, hM⟩ := by
    intro q hq0 hqM
    refine ⟨clsQ q, Subtype.ext ?_⟩
    rw [rot_clsQ hq0, rotOf_eq, hqM, smul_smul, inv_mul_cancel₀ (normSq_ne_zero.mpr hq0),
      one_smul]
  have ne : ∀ {a b c d : ℚ}, (a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 ∨ d ≠ 0) → (⟨a, b, c, d⟩ : ℍ[ℚ]) ≠ 0 := by
    intro a b c d h h0
    have h1 := congrArg QuaternionAlgebra.re h0; have h2 := congrArg QuaternionAlgebra.imI h0
    have h3 := congrArg QuaternionAlgebra.imJ h0; have h4 := congrArg QuaternionAlgebra.imK h0
    simp at h1 h2 h3 h4
    rcases h with h | h | h | h <;> contradiction
  by_cases h0 : 1 + M 0 0 + M 1 1 + M 2 2 = 0
  · by_cases h1 : 1 + M 0 0 - M 1 1 - M 2 2 = 0
    · by_cases h2 : 1 - M 0 0 + M 1 1 - M 2 2 = 0
      · have h3 : 1 - M 0 0 - M 1 1 + M 2 2 ≠ 0 := by intro h3; linarith
        exact key _ (ne (Or.inr (Or.inr (Or.inr h3)))) hspec.2.2.2
      · exact key _ (ne (Or.inr (Or.inr (Or.inl h2)))) hspec.2.2.1
    · exact key _ (ne (Or.inr (Or.inl h1))) hspec.2.1
  · exact key _ (ne (Or.inl h0)) hspec.1

/-- **Rational quaternions and rational rotations.**  Sending the class of a nonzero rational
quaternion `q` to the matrix of `x ↦ q x q⁻¹` on pure quaternions is an isomorphism from the
rational quaternions modulo scalars onto the special orthogonal group of rational `3 × 3` matrices.
-/
theorem rot_isomorphism :
    (∀ q : ℍ[ℚ], q ≠ 0 → ((rot (clsQ q) : SO3) : Matrix (Fin 3) (Fin 3) ℚ) = rotOf q) ∧
      Function.Bijective rot :=
  ⟨fun _ hq => rot_clsQ hq, rot_injective, rot_surjective⟩

end D5.S3.Geometry.Rotations.RationalAxisProducts.RotationIsomorphism
