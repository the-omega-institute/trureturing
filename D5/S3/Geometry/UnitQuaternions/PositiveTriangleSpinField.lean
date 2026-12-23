/- GID: D5/S3/Geometry/UnitQuaternions/PositiveTriangleSpinField
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/PositiveTriangleSpinField
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Quaternion, mathlib/module/Mathlib.Analysis.Real.Sqrt, mathlib/module/Mathlib.FieldTheory.IntermediateField.Basic, mathlib/module/Mathlib.LinearAlgebra.CrossProduct]
   utility: none
   digest: Gives the exact directed Hamilton boundary product and characterizes its projective coefficient fields for positive nondegenerate rational triangles. -/

import Mathlib.Algebra.Quaternion
import Mathlib.Analysis.Real.Sqrt
import Mathlib.FieldTheory.IntermediateField.Basic
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# Projective coefficient fields of positive rational triangles

The directed edge from `a` to `b` has real part `‖a‖‖b‖ + a · b` and vector part
`a × b`. Along `a → b → c → a` the later edge factors multiply on the left.
The product equals `2‖b‖‖c‖` times the representative with vector part
`det ![a, b, c] • a` and scalar part
`A√(BC) + (a · b)√(AC) + (b · c)A + (c · a)√(AB)`, where `A, B, C` are the
squared norms. For rational vertices with nonzero determinant, the vector part
provides a nonzero rational coordinate. Strictly positive pair dots then give a
projective representative over `K` exactly when `K` contains all three pair radicals.
-/

set_option autoImplicit false

open scoped Quaternion
open Matrix

namespace D5.S3.Geometry.UnitQuaternions.PositiveTriangleSpinField

section Algebra

variable {R : Type*} [CommRing R]

/-- A scalar and a three-dimensional vector as a Hamilton quaternion. -/
private def pack (s : R) (a : Fin 3 → R) : ℍ[R] := ⟨s, a 0, a 1, a 2⟩

private def pure (a : Fin 3 → R) : ℍ[R] := pack 0 a

private theorem pure_sq (a : Fin 3 → R) :
    pure a * pure a = (-(a ⬝ᵥ a) : R) • (1 : ℍ[R]) := by
  apply Quaternion.ext <;>
    simp [pure, pack, vec3_dotProduct] <;> ring

private theorem pure_anticomm (a b : Fin 3 → R) :
    pure a * pure b + pure b * pure a = (-(2 * (a ⬝ᵥ b)) : R) • (1 : ℍ[R]) := by
  apply Quaternion.ext <;>
    simp [pure, pack, vec3_dotProduct] <;> ring

/-- Unnormalized edge with a prescribed norm product in its real coordinate. -/
private def edgeWith (r : R) (a b : Fin 3 → R) : ℍ[R] := pack (r + a ⬝ᵥ b) (a ⨯₃ b)

private theorem edgeWith_eq (r : R) (a b : Fin 3 → R) :
    edgeWith r a b = r • (1 : ℍ[R]) - pure b * pure a := by
  apply Quaternion.ext <;>
    simp [edgeWith, pure, pack, vec3_dotProduct, cross_apply] <;> ring

private theorem sandwich (a b c : Fin 3 → R) :
    pure a * (pure c * pure b) * pure a - (a ⬝ᵥ a) • (pure c * pure b) =
      (2 * (a ⬝ᵥ a) * (b ⬝ᵥ c)) • (1 : ℍ[R]) +
        (2 * (a ⬝ᵥ (b ⨯₃ c))) • pure a := by
  simp only [vec3_dotProduct, cross_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two]
  apply Quaternion.ext <;> simp [pure, pack] <;> ring

/-- The directed boundary product for arbitrary square roots of the squared norms. -/
private theorem boundary_with_roots (a b c : Fin 3 → R) (α β γ : R)
    (ha : α * α = a ⬝ᵥ a) (hb : β * β = b ⬝ᵥ b) (hc : γ * γ = c ⬝ᵥ c) :
    edgeWith (γ * α) c a * (edgeWith (β * γ) b c * edgeWith (α * β) a b) =
      (2 * (β * γ)) • pack
        ((a ⬝ᵥ a) * (β * γ) + (a ⬝ᵥ b) * (α * γ) + (b ⬝ᵥ c) * (a ⬝ᵥ a) +
          (c ⬝ᵥ a) * (α * β))
        ((a ⬝ᵥ (b ⨯₃ c)) • a) := by
  let x := pure a
  let y := pure b
  let z := pure c
  have hx : x * x = (-(α * α)) • (1 : ℍ[R]) := by rw [ha]; exact pure_sq a
  have hy : y * y = (-(β * β)) • (1 : ℍ[R]) := by rw [hb]; exact pure_sq b
  have hz : z * z = (-(γ * γ)) • (1 : ℍ[R]) := by rw [hc]; exact pure_sq c
  have h₁ : z * y * (y * x) = (-(β * β)) • (z * x) := by
    calc
      z * y * (y * x) = z * (y * y) * x := by simp only [mul_assoc]
      _ = (-(β * β)) • (z * x) := by
        rw [hy, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one]
  have h₂ : x * z * (z * y) = (-(γ * γ)) • (x * y) := by
    calc
      x * z * (z * y) = x * (z * z) * y := by simp only [mul_assoc]
      _ = (-(γ * γ)) • (x * y) := by
        rw [hz, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one]
  have h₃ : x * z * (z * x) = (γ * γ * (α * α)) • (1 : ℍ[R]) := by
    calc
      x * z * (z * x) = x * (z * z) * x := by simp only [mul_assoc]
      _ = (γ * γ * (α * α)) • (1 : ℍ[R]) := by
        rw [hz, Algebra.mul_smul_comm, Algebra.smul_mul_assoc, mul_one, hx, smul_smul,
          neg_mul_neg]
  have h₄ : x * z * (y * x) = x * (z * y) * x := by simp only [mul_assoc]
  simp only [edgeWith_eq]
  change ((γ * α) • (1 : ℍ[R]) - x * z) *
    (((β * γ) • (1 : ℍ[R]) - z * y) * ((α * β) • (1 : ℍ[R]) - y * x)) = _
  calc
    _ = (2 * (α * α) * (β * β) * (γ * γ)) • (1 : ℍ[R]) -
        (α * β * (γ * γ)) • (y * x + x * y) -
        (α * (β * β) * γ) • (z * x + x * z) +
        (β * γ) • (x * (z * y) * x - (a ⬝ᵥ a) • (z * y)) := by
      simp only [sub_mul, mul_sub, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
        one_mul, mul_one, smul_smul, smul_sub, smul_add, h₁, h₂, h₃, h₄, ← ha]
      apply Quaternion.ext <;>
        simp only [Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub,
          Quaternion.imK_sub, Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
          Quaternion.imK_add, Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul,
          Quaternion.imK_smul, Quaternion.re_one, Quaternion.imI_one, Quaternion.imJ_one,
          Quaternion.imK_one, smul_eq_mul] <;> ring
    _ = _ := by
      rw [show y * x + x * y = _ from pure_anticomm b a,
        show z * x + x * z = _ from pure_anticomm c a,
        show x * (z * y) * x - (a ⬝ᵥ a) • (z * y) = _ from sandwich a b c,
        dotProduct_comm b a, ha]
      apply Quaternion.ext <;>
        simp [pure, pack, Pi.smul_apply] <;> ring

end Algebra

noncomputable section

/-- The directed Hamilton factor from `a` to `b` with the nonnegative real norm product. -/
def edge (a b : Fin 3 → ℝ) : ℍ[ℝ] :=
  let cross := a ⨯₃ b
  ⟨Real.sqrt ((a ⬝ᵥ a) * (b ⬝ᵥ b)) + a ⬝ᵥ b, cross 0, cross 1, cross 2⟩

/-- Edges act from right to left along the orientation `a → b → c → a`. -/
def boundary (a b c : Fin 3 → ℝ) : ℍ[ℝ] :=
  edge c a * (edge b c * edge a b)

/-- The real coordinate of the boundary's projective representative. -/
def boundaryScalar (a b c : Fin 3 → ℝ) : ℝ :=
  (a ⬝ᵥ a) * Real.sqrt ((b ⬝ᵥ b) * (c ⬝ᵥ c)) +
    (a ⬝ᵥ b) * Real.sqrt ((a ⬝ᵥ a) * (c ⬝ᵥ c)) +
    (b ⬝ᵥ c) * (a ⬝ᵥ a) +
    (c ⬝ᵥ a) * Real.sqrt ((a ⬝ᵥ a) * (b ⬝ᵥ b))

/-- The boundary representative whose vector coordinate is the determinant times `a`. -/
def representative (a b c : Fin 3 → ℝ) : ℍ[ℝ] :=
  let v := (Matrix.det ![a, b, c]) • a
  ⟨boundaryScalar a b c, v 0, v 1, v 2⟩

private theorem dot_self_nonneg (a : Fin 3 → ℝ) : 0 ≤ a ⬝ᵥ a := by
  rw [vec3_dotProduct]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

/-- The directed Hamilton boundary product equals the displayed representative
scaled by twice the product of the second and third vertex norms. -/
theorem boundary_eq (a b c : Fin 3 → ℝ) :
    boundary a b c = (2 * Real.sqrt ((b ⬝ᵥ b) * (c ⬝ᵥ c))) • representative a b c := by
  simp only [boundary, edge, representative, boundaryScalar, Real.sqrt_mul (dot_self_nonneg _),
    ← triple_product_eq_det]
  exact boundary_with_roots a b c _ _ _
    (Real.mul_self_sqrt (dot_self_nonneg a)) (Real.mul_self_sqrt (dot_self_nonneg b))
    (Real.mul_self_sqrt (dot_self_nonneg c))

/-- Interpret a rational coordinate vector in real space. -/
def realVector (a : Fin 3 → ℚ) : Fin 3 → ℝ := fun i => a i

/-- A rational triangle whose row determinant is nonzero and whose three directed
pair dots are strictly positive. -/
def IsPositiveTriangle (a b c : Fin 3 → ℚ) : Prop :=
  Matrix.det ![a, b, c] ≠ 0 ∧ 0 < a ⬝ᵥ b ∧ 0 < b ⬝ᵥ c ∧ 0 < c ⬝ᵥ a

/-- The product of the Euclidean norms of two rational vectors, as a real radical. -/
def pairNormRadical (a b : Fin 3 → ℚ) : ℝ :=
  Real.sqrt (((a ⬝ᵥ a : ℚ) : ℝ) * ((b ⬝ᵥ b : ℚ) : ℝ))

/-- Projective representability over a real subfield by a nonzero real rescaling. -/
def HasProjectiveCoefficients (K : IntermediateField ℚ ℝ) (q : ℍ[ℝ]) : Prop :=
  q ≠ 0 ∧ ∃ k : ℝ, k ≠ 0 ∧
    ((k • q).re ∈ K ∧ (k • q).imI ∈ K ∧ (k • q).imJ ∈ K ∧ (k • q).imK ∈ K)

private theorem projective_coefficients_smul (K : IntermediateField ℚ ℝ) (q : ℍ[ℝ])
    {scale : ℝ} (h : scale ≠ 0) :
    HasProjectiveCoefficients K (scale • q) ↔ HasProjectiveCoefficients K q := by
  have hzero : scale • q ≠ 0 ↔ q ≠ 0 := by simp [h]
  unfold HasProjectiveCoefficients
  rw [hzero, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨k, hk, hcoeff⟩
    exact ⟨k * scale, mul_ne_zero hk h, by simpa only [smul_smul] using hcoeff⟩
  · rintro ⟨k, hk, hcoeff⟩
    exact ⟨k / scale, div_ne_zero hk h, by rwa [smul_smul, div_mul_cancel₀ _ h]⟩

private theorem projective_coefficients_pack (K : IntermediateField ℚ ℝ) (s : ℝ) (v : Fin 3 → ℝ)
    (hv : ∀ i, v i ∈ K) {i : Fin 3} (hi : v i ≠ 0) :
    HasProjectiveCoefficients K (pack s v) ↔ s ∈ K := by
  have hcoords (k : ℝ) :
      (k * v 0 ∈ K ∧ k * v 1 ∈ K ∧ k * v 2 ∈ K) ↔ ∀ j, k * v j ∈ K := by
    constructor
    · rintro ⟨h₀, h₁, h₂⟩ j
      fin_cases j
      · exact h₀
      · exact h₁
      · exact h₂
    · intro h
      exact ⟨h 0, h 1, h 2⟩
  have hpack : pack s v ≠ 0 := by
    intro h
    apply hi
    fin_cases i
    · exact congrArg QuaternionAlgebra.imI h
    · exact congrArg QuaternionAlgebra.imJ h
    · exact congrArg QuaternionAlgebra.imK h
  rw [HasProjectiveCoefficients, and_iff_right hpack]
  change (∃ k : ℝ, k ≠ 0 ∧ (k * s ∈ K ∧ k * v 0 ∈ K ∧ k * v 1 ∈ K ∧ k * v 2 ∈ K)) ↔ _
  simp only [hcoords]
  constructor
  · rintro ⟨k, hk, hs, hv'⟩
    have hk_mem := K.div_mem (hv' i) (hv i)
    rw [mul_div_cancel_right₀ _ hi] at hk_mem
    have hs_mem := K.div_mem hs hk_mem
    rwa [mul_comm k s, mul_div_cancel_right₀ _ hk] at hs_mem
  · intro hs
    exact ⟨1, one_ne_zero, by simpa only [one_mul] using And.intro hs hv⟩

/-- With a nonzero vector coordinate and all vector coordinates in the candidate
field, the boundary is representable over that field exactly when its scalar is in it. -/
private theorem boundary_coefficients_iff_scalar_mem (K : IntermediateField ℚ ℝ) (a b c : Fin 3 → ℝ)
    (hb : 0 < b ⬝ᵥ b) (hc : 0 < c ⬝ᵥ c)
    (hv : ∀ i, (Matrix.det ![a, b, c]) * a i ∈ K)
    {i : Fin 3} (hi : (Matrix.det ![a, b, c]) * a i ≠ 0) :
    HasProjectiveCoefficients K (boundary a b c) ↔ boundaryScalar a b c ∈ K := by
  rw [boundary_eq, projective_coefficients_smul K _ (mul_pos two_pos
    (Real.sqrt_pos.mpr (mul_pos hb hc))).ne']
  exact projective_coefficients_pack K _ _ hv hi

/-- For rational inputs every vector coordinate is the cast of the same
determinant-times-coordinate product computed in `ℚ`. -/
private theorem rational_vector_coordinate (a b c : Fin 3 → ℚ) (i : Fin 3) :
    Matrix.det ![realVector a, realVector b, realVector c] * realVector a i =
      (((Matrix.det ![a, b, c]) * a i : ℚ) : ℝ) := by
  let rows : Matrix (Fin 3) (Fin 3) ℚ := ![a, b, c]
  have hrows : ![realVector a, realVector b, realVector c] =
      rows.map (fun q : ℚ => (q : ℝ)) := by
    funext row col
    fin_cases row <;> rfl
  change _ = ((rows.det * a i : ℚ) : ℝ)
  rw [hrows, Rat.cast_mul, Rat.cast_det]
  rfl

private theorem rat_mem (K : IntermediateField ℚ ℝ) (r : ℚ) : (r : ℝ) ∈ K :=
  K.algebraMap_mem r

/-- Recover a term of a positive three-term sum by squaring the other two terms. -/
private theorem mem_of_sum_of_three (K : IntermediateField ℚ ℝ)
    {s x y z : ℝ} {p q r k : ℚ} (hs : s ∈ K) (hs_pos : 0 < s)
    (hk : 0 < (k : ℝ)) (hsum : s = x + y + z)
    (hx : x ^ 2 = (p : ℝ)) (hy : y ^ 2 = (q : ℝ)) (hz : z ^ 2 = (r : ℝ))
    (hyz : y * z = (k : ℝ) * x) : x ∈ K := by
  have hden : 0 < 2 * (s + (k : ℝ)) := by positivity
  have hnum : s ^ 2 + (p : ℝ) - (q : ℝ) - (r : ℝ) = x * (2 * (s + (k : ℝ))) := by
    rw [hsum, ← hx, ← hy, ← hz]
    linear_combination 2 * hyz
  rw [← (div_eq_iff hden.ne').2 hnum]
  exact K.div_mem (K.sub_mem (K.sub_mem (K.add_mem (K.pow_mem hs 2) (rat_mem K p))
    (rat_mem K q)) (rat_mem K r)) (K.mul_mem (show (2 : ℝ) ∈ K by simp)
    (K.add_mem hs (rat_mem K k)))

/-- Two pair radicals with a common positive norm multiply to that norm times
the third pair radical. -/
private theorem sqrt_pair_mul {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    √(a * b) * √(a * c) = a * √(b * c) := by
  rw [Real.sqrt_mul ha, Real.sqrt_mul ha, Real.sqrt_mul hb]
  calc
    _ = (√a) ^ 2 * (√b * √c) := by ring
    _ = _ := by rw [Real.sq_sqrt ha]

private theorem weighted_sqrt_sq (d e f : ℚ) (he : 0 ≤ (e : ℝ)) (hf : 0 ≤ (f : ℝ)) :
    ((d : ℝ) * √((e : ℝ) * f)) ^ 2 = ((d ^ 2 * e * f : ℚ) : ℝ) := by
  push_cast
  rw [mul_pow, Real.sq_sqrt (mul_nonneg he hf), mul_assoc]

/-- The scalar coordinate expressed in rational squared norms and dots. -/
private def faceScalar (A B C u v w : ℚ) : ℝ :=
  (A : ℝ) * √((B : ℝ) * C) + (u : ℝ) * √((A : ℝ) * C) + (v : ℝ) * A +
    (w : ℝ) * √((A : ℝ) * B)

/-- Membership of the scalar is equivalent to membership of each pair radical.
The rational offset can have either sign. -/
private theorem faceScalar_mem_iff (K : IntermediateField ℚ ℝ) {A B C u v w : ℚ}
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C) (hu : 0 < u) (hw : 0 < w) :
    faceScalar A B C u v w ∈ K ↔
      √((B : ℝ) * C) ∈ K ∧ √((A : ℝ) * C) ∈ K ∧ √((A : ℝ) * B) ∈ K := by
  have hAr : 0 < (A : ℝ) := by exact_mod_cast hA
  have hBr : 0 < (B : ℝ) := by exact_mod_cast hB
  have hCr : 0 < (C : ℝ) := by exact_mod_cast hC
  have hur : 0 < (u : ℝ) := by exact_mod_cast hu
  have hwr : 0 < (w : ℝ) := by exact_mod_cast hw
  let x := (A : ℝ) * √((B : ℝ) * C)
  let y := (u : ℝ) * √((A : ℝ) * C)
  let z := (w : ℝ) * √((A : ℝ) * B)
  let s := x + y + z
  have hs_pos : 0 < s := by dsimp [s, x, y, z]; positivity
  have hx : x ^ 2 = ((A ^ 2 * B * C : ℚ) : ℝ) :=
    weighted_sqrt_sq A B C hBr.le hCr.le
  have hy : y ^ 2 = ((u ^ 2 * A * C : ℚ) : ℝ) :=
    weighted_sqrt_sq u A C hAr.le hCr.le
  have hz : z ^ 2 = ((w ^ 2 * A * B : ℚ) : ℝ) :=
    weighted_sqrt_sq w A B hAr.le hBr.le
  have hyz : y * z = ((u * w : ℚ) : ℝ) * x := by
    dsimp [x, y, z]
    push_cast
    rw [show (↑u * √(↑A * ↑C)) * (↑w * √(↑A * ↑B)) =
        (u : ℝ) * w * (√((A : ℝ) * B) * √((A : ℝ) * C)) by ring]
    rw [sqrt_pair_mul hAr.le hBr.le]
  have hzx : z * x = ((A * w * B / u : ℚ) : ℝ) * y := by
    dsimp [x, y, z]
    push_cast
    rw [show (↑w * √(↑A * ↑B)) * (↑A * √(↑B * ↑C)) =
        (A : ℝ) * w * (√((B : ℝ) * A) * √((B : ℝ) * C)) by
      rw [mul_comm (A : ℝ) (B : ℝ)]
      ring]
    rw [sqrt_pair_mul hBr.le hAr.le]
    field_simp
  have hxy : x * y = ((A * u * C / w : ℚ) : ℝ) * z := by
    dsimp [x, y, z]
    push_cast
    rw [show (↑A * √(↑B * ↑C)) * (↑u * √(↑A * ↑C)) =
        (A : ℝ) * u * (√((C : ℝ) * A) * √((C : ℝ) * B)) by
      rw [mul_comm (C : ℝ) (A : ℝ), mul_comm (C : ℝ) (B : ℝ)]
      ring]
    rw [sqrt_pair_mul hCr.le hAr.le]
    field_simp
  constructor
  · intro hScalar
    have hs : s ∈ K := by
      have h := K.sub_mem hScalar (K.mul_mem (rat_mem K v) (rat_mem K A))
      convert h using 1
      dsimp [s, x, y, z, faceScalar]
      ring
    have hx_mem := mem_of_sum_of_three K hs hs_pos (by push_cast; positivity)
      rfl hx hy hz hyz
    have hy_mem := mem_of_sum_of_three K hs hs_pos (by push_cast; positivity)
      (show s = y + z + x by dsimp [s]; ring) hy hz hx hzx
    have hz_mem := mem_of_sum_of_three K hs hs_pos (by push_cast; positivity)
      (show s = z + x + y by dsimp [s]; ring) hz hx hy hxy
    have remove_weight (d : ℚ) (hd : (d : ℝ) ≠ 0) {r : ℝ}
        (h : (d : ℝ) * r ∈ K) : r ∈ K := by
      have hdiv := K.div_mem h (rat_mem K d)
      rwa [mul_div_cancel_left₀ _ hd] at hdiv
    exact ⟨remove_weight A hAr.ne' hx_mem, remove_weight u hur.ne' hy_mem,
      remove_weight w hwr.ne' hz_mem⟩
  · rintro ⟨hbc, hac, hab⟩
    exact K.add_mem (K.add_mem (K.add_mem (K.mul_mem (rat_mem K A) hbc)
      (K.mul_mem (rat_mem K u) hac)) (K.mul_mem (rat_mem K v) (rat_mem K A)))
      (K.mul_mem (rat_mem K w) hab)

private theorem real_dot (a b : Fin 3 → ℚ) :
    realVector a ⬝ᵥ realVector b = ((a ⬝ᵥ b : ℚ) : ℝ) := by
  simp [realVector, vec3_dotProduct]

private theorem sqNorm_pos_of_dot_pos {a b : Fin 3 → ℚ} (hab : 0 < a ⬝ᵥ b) :
    0 < a ⬝ᵥ a := by
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! hcoords
    have ha : a = 0 := funext hcoords
    simp [ha] at hab
  exact Finset.sum_pos' (fun j _ => mul_self_nonneg (a j))
    ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

/-- A nondegenerate rational triangle with positive pair dots admits a projective
Hamilton boundary over `K` exactly when all three pair norm radicals belong to `K`. -/
theorem boundary_coefficients_iff (K : IntermediateField ℚ ℝ) {a b c : Fin 3 → ℚ}
    (h : IsPositiveTriangle a b c) :
    HasProjectiveCoefficients K (boundary (realVector a) (realVector b) (realVector c)) ↔
      pairNormRadical a b ∈ K ∧ pairNormRadical b c ∈ K ∧ pairNormRadical c a ∈ K := by
  obtain ⟨hdet, hab, hbc, hca⟩ := h
  have ha := sqNorm_pos_of_dot_pos hab
  have hb := sqNorm_pos_of_dot_pos hbc
  have hc := sqNorm_pos_of_dot_pos hca
  have hbR : 0 < realVector b ⬝ᵥ realVector b := by
    rw [real_dot]
    exact_mod_cast hb
  have hcR : 0 < realVector c ⬝ᵥ realVector c := by
    rw [real_dot]
    exact_mod_cast hc
  have hv (i : Fin 3) :
      Matrix.det ![realVector a, realVector b, realVector c] * realVector a i ∈ K := by
    rw [rational_vector_coordinate]
    exact rat_mem K _
  obtain ⟨i, hi⟩ : ∃ i, a i ≠ 0 := by
    by_contra! hcoords
    have ha0 : a = 0 := funext hcoords
    simp [ha0] at hab
  have hanchor :
      Matrix.det ![realVector a, realVector b, realVector c] * realVector a i ≠ 0 := by
    rw [rational_vector_coordinate]
    exact_mod_cast mul_ne_zero hdet hi
  rw [boundary_coefficients_iff_scalar_mem K _ _ _ hbR hcR hv hanchor]
  have hscalar :
      boundaryScalar (realVector a) (realVector b) (realVector c) =
        faceScalar (a ⬝ᵥ a) (b ⬝ᵥ b) (c ⬝ᵥ c) (a ⬝ᵥ b) (b ⬝ᵥ c) (c ⬝ᵥ a) := by
    simp only [boundaryScalar, faceScalar, real_dot]
  rw [hscalar, faceScalar_mem_iff K ha hb hc hab hca]
  simp only [pairNormRadical, mul_comm ((c ⬝ᵥ c : ℚ) : ℝ) ((a ⬝ᵥ a : ℚ) : ℝ)]
  exact ⟨fun hmem => ⟨hmem.2.2, hmem.1, hmem.2.1⟩,
    fun hmem => ⟨hmem.2.1, hmem.2.2, hmem.1⟩⟩

end

end D5.S3.Geometry.UnitQuaternions.PositiveTriangleSpinField
