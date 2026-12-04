/- GID: D5/S3/Geometry/UnitQuaternions/CentralOctantHamiltonLaw
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/CentralOctantHamiltonLaw
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.Determinant.Basic, mathlib/module/Mathlib.Algebra.Quaternion]
   utility: none
   digest: Proves the Gram, determinant, integral Hamilton product and projective phase laws at every depth of the central octant recursion. -/

import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Algebra.Quaternion
import D5.S3.Geometry.UnitQuaternions.OctantEdgeSumFrame
import D5.S3.Geometry.UnitQuaternions.PositiveTriangleSpinField

/-!
# The central octant Hamilton law

In the oriented coordinate octant, the central child replaces the columns
`a,b,c` by `a+b,b+c,c+a`. Right multiplication by the identity plus the
three-cycle matrix implements this operation on integer coordinates.
At depth `n` the Gram matrix is `I + hₙ J`, where `J` is the all-ones matrix
and `1 + 3hₙ = 4ⁿ`. The determinant is `2ⁿ`.

Writing `s = 1 + hₙ`, each edge factor uses the common squared norm `s`
in place of the norm product. The directed Hamilton product is `2s` times
the quaternion with scalar `s(1+4hₙ)` and vector `2ⁿ a`. Its squared
vector-to-scalar ratio gives the squared tangent of the quaternion phase.
-/

set_option autoImplicit false

open scoped Quaternion
open Matrix

namespace D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw

open OctantEdgeSumFrame

/-- The triangle reached by taking the canonical central child `n` times. -/
def centralTriangle : ℕ → Triangle
  | 0 => root
  | n + 1 => centralChild (centralTriangle n)

/-- The three coordinates of a canonical octant ray as integers. -/
def intVector (v : Vertex) : Fin 3 → ℤ := ![(v.x : ℤ), (v.y : ℤ), (v.z : ℤ)]

/-- The columns are the integer representatives of the rays in boundary order. -/
def columns (t : Triangle) : Matrix (Fin 3) (Fin 3) ℤ :=
  (Matrix.of ![intVector t.a, intVector t.b, intVector t.c])ᵀ

/-- The forward three-cycle on column indices. -/
def cycleMatrix : Matrix (Fin 3) (Fin 3) ℤ := !![0, 0, 1; 1, 0, 0; 0, 1, 0]

/-- The integer matrix that takes the three adjacent column sums. -/
def centralMatrix : Matrix (Fin 3) (Fin 3) ℤ := 1 + cycleMatrix

/-- The matrix `I + h J`, where every entry of `J` is one. -/
def gramMatrix (h : ℤ) : Matrix (Fin 3) (Fin 3) ℤ := 1 + Matrix.of (fun _ _ => h)

/-- The common off-diagonal Gram entry along the central recursion. -/
def gramOffset : ℕ → ℤ
  | 0 => 0
  | n + 1 => 4 * gramOffset n + 1

/-- The canonical edge sum is matrix multiplication over the three integer coordinates. -/
theorem columns_centralChild (t : Triangle) :
    columns (centralChild t) = columns t * centralMatrix := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [columns, centralChild, intVector, Vertex.add, centralMatrix, cycleMatrix,
      Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, Matrix.transpose_apply, add_comm]

private theorem columns_root : columns root = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> decide

/-- Powers of the same integer matrix give the columns at every depth. -/
theorem columns_centralTriangle (n : ℕ) : columns (centralTriangle n) = centralMatrix ^ n := by
  induction n with
  | zero => simpa [centralTriangle] using columns_root
  | succ n ih => rw [centralTriangle, columns_centralChild, ih, pow_succ]

/-- The Gram offset is nonnegative and satisfies the closed formula. -/
theorem offset_spec (n : ℕ) :
    0 ≤ gramOffset n ∧ 1 + 3 * gramOffset n = 4 ^ n := by
  induction n with
  | zero => norm_num [gramOffset]
  | succ n ih =>
    rw [gramOffset, pow_succ]
    constructor <;> linarith [ih.1, ih.2]

private theorem gram_step (h : ℤ) :
    centralMatrixᵀ * (gramMatrix h) * centralMatrix =
      gramMatrix (4 * h + 1) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [centralMatrix, cycleMatrix, gramMatrix, Matrix.mul_apply, Fin.sum_univ_three,
      Matrix.one_apply] <;> ring

/-- The integer column Gram matrix has diagonal `1 + hₙ` and off-diagonal `hₙ`. -/
theorem centralMatrix_gram (n : ℕ) :
    (centralMatrix ^ n)ᵀ * centralMatrix ^ n = gramMatrix (gramOffset n) := by
  induction n with
  | zero =>
    rw [pow_zero, transpose_one, one_mul, gramOffset]
    ext i j
    simp [gramMatrix]
  | succ n ih =>
    calc
      _ = centralMatrixᵀ * ((centralMatrix ^ n)ᵀ * centralMatrix ^ n) * centralMatrix := by
        simp only [pow_succ, Matrix.transpose_mul, mul_assoc]
      _ = _ := by rw [ih, gramOffset, gram_step]

/-- The integer determinant gives the oriented volume of the depth-`n` columns. -/
theorem centralMatrix_det (n : ℕ) : (centralMatrix ^ n).det = 2 ^ n := by
  rw [Matrix.det_pow]
  have h : centralMatrix.det = 2 := by decide
  rw [h]


private theorem dot_eq_intVector (u v : Vertex) :
    intVector u ⬝ᵥ intVector v = (u.dot v : ℤ) := by
  simp [intVector, Vertex.dot, add_assoc]

/-- All three canonical rays have squared norm `1 + hₙ` and all three pair dots
are `hₙ`. -/
theorem centralTriangle_dots (n : ℕ) :
    let t := centralTriangle n
    let h := gramOffset n
    (t.a.sqNorm : ℤ) = 1 + h ∧ (t.b.sqNorm : ℤ) = 1 + h ∧
      (t.c.sqNorm : ℤ) = 1 + h ∧ (t.a.dot t.b : ℤ) = h ∧
      (t.b.dot t.c : ℤ) = h ∧ (t.c.dot t.a : ℤ) = h := by
  let t := centralTriangle n
  have gram : (columns t)ᵀ * columns t = gramMatrix (gramOffset n) := by
    rw [show columns t = centralMatrix ^ n from columns_centralTriangle n, centralMatrix_gram]
  have entry (i j : Fin 3) :
      ![intVector t.a, intVector t.b, intVector t.c] i ⬝ᵥ
        ![intVector t.a, intVector t.b, intVector t.c] j =
      (gramMatrix (gramOffset n)) i j := by
    simpa only [Matrix.mul_apply, columns, Matrix.transpose_apply, Matrix.of_apply, dotProduct]
      using congrArg (fun m : Matrix (Fin 3) (Fin 3) ℤ => m i j) gram
  have diagonal (i : Fin 3) := entry i i
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [dot_eq_intVector, gramMatrix, Vertex.sqNorm] using diagonal 0
  · simpa [dot_eq_intVector, gramMatrix, Vertex.sqNorm] using diagonal 1
  · simpa [dot_eq_intVector, gramMatrix, Vertex.sqNorm] using diagonal 2
  · simpa [dot_eq_intVector, gramMatrix, Matrix.one_apply] using entry 0 1
  · simpa [dot_eq_intVector, gramMatrix, Matrix.one_apply] using entry 1 2
  · simpa [dot_eq_intVector, gramMatrix, Matrix.one_apply] using entry 2 0

/-- The canonical integer edge factor, used here only on pairs of equal squared norm. -/
private def integerEdge (u v : Vertex) : ℍ[ℤ] :=
  ⟨(u.sqNorm : ℤ) + (u.dot v : ℤ),
    (u.y : ℤ) * v.z - (u.z : ℤ) * v.y,
    (u.z : ℤ) * v.x - (u.x : ℤ) * v.z,
    (u.x : ℤ) * v.y - (u.y : ℤ) * v.x⟩

/-- The integer Hamilton product around the depth-`n` triangle in boundary order. -/
def integerBoundary (n : ℕ) : ℍ[ℤ] :=
  let t := centralTriangle n
  integerEdge t.c t.a * (integerEdge t.b t.c * integerEdge t.a t.b)

private def realVector (v : Vertex) : Fin 3 → ℝ := ![(v.x : ℝ), (v.y : ℝ), (v.z : ℝ)]

private theorem real_dot (u v : Vertex) :
    realVector u ⬝ᵥ realVector v = (u.dot v : ℝ) := by
  simp [realVector, Vertex.dot, add_assoc]

private def realQuaternion (q : ℍ[ℤ]) : ℍ[ℝ] :=
  ⟨q.re, q.imI, q.imJ, q.imK⟩

private theorem realQuaternion_injective : Function.Injective realQuaternion := by
  intro p q h
  apply Quaternion.ext
  · exact_mod_cast (show (p.re : ℝ) = (q.re : ℝ) from
      congrArg QuaternionAlgebra.re h)
  · exact_mod_cast (show (p.imI : ℝ) = (q.imI : ℝ) from
      congrArg QuaternionAlgebra.imI h)
  · exact_mod_cast (show (p.imJ : ℝ) = (q.imJ : ℝ) from
      congrArg QuaternionAlgebra.imJ h)
  · exact_mod_cast (show (p.imK : ℝ) = (q.imK : ℝ) from
      congrArg QuaternionAlgebra.imK h)

private theorem realQuaternion_mul (p q : ℍ[ℤ]) :
    realQuaternion (p * q) = realQuaternion p * realQuaternion q := by
  apply Quaternion.ext <;>
    simp [realQuaternion, sub_eq_add_neg]

private theorem edge_real (u v : Vertex) (h : u.sqNorm = v.sqNorm) :
    PositiveTriangleSpinField.edge (realVector u) (realVector v) =
      realQuaternion (integerEdge u v) := by
  have radical : Real.sqrt
      ((realVector u ⬝ᵥ realVector u) * (realVector v ⬝ᵥ realVector v)) = (u.sqNorm : ℝ) := by
    rw [real_dot, real_dot, ← Vertex.sqNorm, ← Vertex.sqNorm, ← h,
      Real.sqrt_mul_self (Nat.cast_nonneg _)]
  change (⟨Real.sqrt
    ((realVector u ⬝ᵥ realVector u) * (realVector v ⬝ᵥ realVector v)) +
      realVector u ⬝ᵥ realVector v, (realVector u ⨯₃ realVector v) 0,
    (realVector u ⨯₃ realVector v) 1, (realVector u ⨯₃ realVector v) 2⟩ : ℍ[ℝ]) = _
  rw [radical, real_dot]
  apply Quaternion.ext <;> simp [integerEdge, realQuaternion, realVector, cross_apply]

private theorem determinant_real (t : Triangle) :
    Matrix.det (Matrix.of ![realVector t.a, realVector t.b, realVector t.c]) = ((columns t).det : ℝ) := by
  rw [columns, Matrix.det_transpose]
  simp [Matrix.det_fin_three, realVector, intVector]

/-- An integer projective representative of the depth-`n` boundary rotor. -/
def representative (n : ℕ) : ℍ[ℤ] :=
  let h := gramOffset n
  let a := (centralTriangle n).a
  ⟨(1 + h) * (1 + 4 * h), 2 ^ n * a.x, 2 ^ n * a.y, 2 ^ n * a.z⟩

/-- The integer boundary at every depth has the common scale twice the squared
vertex norm. At depth three the left side is definitionally `centralBoundary`. -/
theorem integerBoundary_eq (n : ℕ) :
    integerBoundary n = (2 * (1 + gramOffset n)) • representative n := by
  let t := centralTriangle n
  let h := gramOffset n
  let s := 1 + h
  obtain ⟨ha, hb, hc, hab, hbc, hca⟩ := centralTriangle_dots n
  change (t.a.sqNorm : ℤ) = s at ha
  change (t.b.sqNorm : ℤ) = s at hb
  change (t.c.sqNorm : ℤ) = s at hc
  have habNorm : t.a.sqNorm = t.b.sqNorm := by exact_mod_cast ha.trans hb.symm
  have hbcNorm : t.b.sqNorm = t.c.sqNorm := by exact_mod_cast hb.trans hc.symm
  have hcaNorm : t.c.sqNorm = t.a.sqNorm := by exact_mod_cast hc.trans ha.symm
  have dotSelf (v : Vertex) (hv : (v.sqNorm : ℤ) = s) :
      realVector v ⬝ᵥ realVector v = (s : ℝ) := by
    rw [real_dot, ← Vertex.sqNorm]
    exact_mod_cast hv
  have dotPair (u v : Vertex) (hv : (u.dot v : ℤ) = h) :
      realVector u ⬝ᵥ realVector v = (h : ℝ) := by
    rw [real_dot]
    exact_mod_cast hv
  have hs : 0 ≤ (s : ℝ) := by rw [← dotSelf t.a ha, real_dot]; positivity
  have hdet : Matrix.det (Matrix.of ![realVector t.a, realVector t.b, realVector t.c]) =
      (2 : ℝ) ^ n := by
    rw [determinant_real, show columns t = centralMatrix ^ n from columns_centralTriangle n,
      centralMatrix_det]
    push_cast
    rfl
  have hboundary :=
    PositiveTriangleSpinField.boundary_eq (realVector t.a) (realVector t.b) (realVector t.c)
  have hcast : PositiveTriangleSpinField.boundary
      (realVector t.a) (realVector t.b) (realVector t.c) =
      realQuaternion (integerBoundary n) := by
    unfold PositiveTriangleSpinField.boundary integerBoundary
    rw [edge_real t.c t.a hcaNorm, edge_real t.b t.c hbcNorm, edge_real t.a t.b habNorm,
      ← realQuaternion_mul, ← realQuaternion_mul]
  rw [hcast] at hboundary
  apply realQuaternion_injective
  rw [hboundary]
  unfold PositiveTriangleSpinField.representative PositiveTriangleSpinField.boundaryScalar
  rw [dotSelf t.a ha, dotSelf t.b hb, dotSelf t.c hc,
    dotPair t.a t.b hab, dotPair t.b t.c hbc, dotPair t.c t.a hca, Real.sqrt_mul_self hs]
  change (2 * (s : ℝ)) •
    (⟨(s : ℝ) * s + h * s + h * s + h * s,
      Matrix.det (Matrix.of ![realVector t.a, realVector t.b, realVector t.c]) * (realVector t.a) 0,
      Matrix.det (Matrix.of ![realVector t.a, realVector t.b, realVector t.c]) * (realVector t.a) 1,
      Matrix.det (Matrix.of ![realVector t.a, realVector t.b, realVector t.c]) * (realVector t.a) 2⟩
      : ℍ[ℝ]) = _
  rw [hdet]
  have hscalar : (s : ℝ) * s + h * s + h * s + h * s =
      (1 + (h : ℝ)) * (1 + 4 * (h : ℝ)) := by
    simp only [s, Int.cast_add, Int.cast_one]
    ring
  rw [hscalar]
  apply Quaternion.ext <;> simp [realQuaternion, representative, realVector, s, h, t]

/-- Squared tangent of the phase, given by the squared imaginary length
over the squared scalar coordinate, for a quaternion with nonzero scalar. -/
def phaseSq (q : ℍ[ℤ]) : ℚ :=
  ((q.imI : ℚ) ^ 2 + (q.imJ : ℚ) ^ 2 + (q.imK : ℚ) ^ 2) / (q.re : ℚ) ^ 2

private theorem phaseSq_smul (k : ℤ) (hk : k ≠ 0) (q : ℍ[ℤ]) :
    phaseSq (k • q) = phaseSq q := by
  have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
  unfold phaseSq
  rw [show ((k • q).imI : ℚ) = (k : ℚ) * q.imI by simp,
      show ((k • q).imJ : ℚ) = (k : ℚ) * q.imJ by simp,
      show ((k • q).imK : ℚ) = (k : ℚ) * q.imK by simp,
      show ((k • q).re : ℚ) = (k : ℚ) * q.re by simp]
  rw [mul_pow, mul_pow, mul_pow, mul_pow, ← mul_add, ← mul_add]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hk')

/-- The positive scalar makes the phase ratio well-defined at every depth,
and the displayed quotient is the phase square of the canonical integer boundary. -/
theorem phaseSq_integerBoundary (n : ℕ) :
    let h : ℚ := (gramOffset n : ℚ)
    0 < (integerBoundary n).re ∧
      phaseSq (integerBoundary n) = 4 ^ n / ((1 + h) * (1 + 4 * h) ^ 2) := by
  let h := gramOffset n
  let s := 1 + h
  let a := (centralTriangle n).a
  have hh : 0 ≤ h := (offset_spec n).1
  have hs : 0 < s := by dsimp [s]; omega
  have hl : 0 < 1 + 4 * h := by omega
  have hk : 0 < 2 * s := mul_pos two_pos hs
  have ha : (a.sqNorm : ℤ) = s := (centralTriangle_dots n).1
  have ha' : (a.x : ℚ) ^ 2 + (a.y : ℚ) ^ 2 + (a.z : ℚ) ^ 2 = (s : ℚ) := by
    rw [pow_two, pow_two, pow_two]
    exact_mod_cast ha
  have hs' : (s : ℚ) ≠ 0 := by exact_mod_cast hs.ne'
  have hl' : 1 + 4 * (h : ℚ) ≠ 0 := by exact_mod_cast hl.ne'
  rw [integerBoundary_eq]
  constructor
  · exact mul_pos hk (mul_pos hs hl)
  · rw [phaseSq_smul (2 * s) hk.ne', phaseSq]
    change (((2 ^ n * (a.x : ℤ) : ℤ) : ℚ) ^ 2 +
      ((2 ^ n * (a.y : ℤ) : ℤ) : ℚ) ^ 2 + ((2 ^ n * (a.z : ℤ) : ℤ) : ℚ) ^ 2) /
      ((s * (1 + 4 * h) : ℤ) : ℚ) ^ 2 =
      4 ^ n / ((1 + (h : ℚ)) * (1 + 4 * (h : ℚ)) ^ 2)
    push_cast
    rw [mul_pow, mul_pow, mul_pow, ← mul_add, ← mul_add, ha',
      ← pow_mul, mul_comm n 2, pow_mul]
    norm_num
    have hs_eq : 1 + (h : ℚ) = (s : ℚ) := by simp [s]
    rw [hs_eq]
    field_simp

end D5.S3.Geometry.UnitQuaternions.CentralOctantHamiltonLaw
