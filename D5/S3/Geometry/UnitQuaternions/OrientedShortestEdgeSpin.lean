/- GID: D5/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/OrientedShortestEdgeSpin
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Quaternion, mathlib/module/Mathlib.LinearAlgebra.CrossProduct, mathlib/module/Mathlib.LinearAlgebra.Matrix.DotProduct, mathlib/module/Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse]
   utility: none
   digest: Identifies the Hamilton edges and frame boundary fields with oriented shortest rotations. -/

import D5.S3.Geometry.UnitQuaternions.OctantFrameProjectiveFields
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Oriented shortest Hamilton edge rotations

For unit directions `u, v`, the Hamilton element `m = 1 - v*u` (with pure quaternion
embeddings) has coordinates `(1 + u · v, u × v)`. Division by its norm gives the
positive-real lift of the shortest rotation. For any unit intertwiner `s`,
the real part of `s * star m` is `2 * s.re`. Its absolute value is bounded by
the norm of `m`, yielding global minimality through the decreasing arccosine.

Positive edge scalings multiply around the boundary in Hamilton order. They
preserve the projective coefficient criterion for every intermediate field.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped Matrix Quaternion
open Matrix
open D5.S3.Geometry.UnitQuaternions.PositiveTriangleSpinField

namespace D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin

noncomputable section

/-- The Euclidean length of a real triple in ray coordinates. -/
def rayNorm (p : Fin 3 → ℝ) : ℝ := Real.sqrt (p ⬝ᵥ p)

/-- The normalized direction of a nonzero ray representative. -/
def direction (p : Fin 3 → ℝ) : Fin 3 → ℝ := (rayNorm p)⁻¹ • p

/-- Embed a real triple as a pure Hamilton quaternion. -/
def pure (u : Fin 3 → ℝ) : ℍ[ℝ] := ⟨0, u 0, u 1, u 2⟩

/-- The imaginary coordinates of a Hamilton quaternion. -/
def imaginary (r : ℍ[ℝ]) : Fin 3 → ℝ := ![r.imI, r.imJ, r.imK]

/-- The principal rotation angle of a unit Hamilton quaternion, in radians.
The absolute value accounts for the two lifts of a rotation. -/
def principalAngle (s : ℍ[ℝ]) : ℝ := 2 * Real.arccos |s.re|

theorem principalAngle_mem_Icc (s : ℍ[ℝ]) : principalAngle s ∈ Set.Icc 0 Real.pi := by
  refine ⟨mul_nonneg two_pos.le (Real.arccos_nonneg _), ?_⟩
  have h := Real.arccos_le_pi_div_two.mpr (abs_nonneg s.re)
  unfold principalAngle
  linarith

private theorem re_sq_le_normSq (s : ℍ[ℝ]) : s.re ^ 2 ≤ Quaternion.normSq s := by
  rw [Quaternion.normSq_def']
  nlinarith [sq_nonneg s.imI, sq_nonneg s.imJ, sq_nonneg s.imK]

private theorem cos_principalAngle (s : ℍ[ℝ]) (hs : Quaternion.normSq s = 1) :
    Real.cos (principalAngle s) = 2 * s.re ^ 2 - 1 := by
  have hre : |s.re| ≤ 1 := by
    have h := re_sq_le_normSq s
    rw [hs, ← sq_abs] at h
    nlinarith [abs_nonneg s.re]
  rw [principalAngle, Real.cos_two_mul, Real.cos_arccos ((by norm_num : (-1 : ℝ) ≤ 0).trans (abs_nonneg _)) hre, sq_abs]

private def aligned (u v : Fin 3 → ℝ) : ℍ[ℝ] := 1 - pure v * pure u

private theorem aligned_coords (u v : Fin 3 → ℝ) :
    aligned u v = ⟨1 + u ⬝ᵥ v, (u ⨯₃ v) 0, (u ⨯₃ v) 1, (u ⨯₃ v) 2⟩ := by
  apply Quaternion.ext <;> simp [aligned, pure, vec3_dotProduct, cross_apply] <;> ring

private def alignedNorm (u v : Fin 3 → ℝ) : ℝ := Real.sqrt (2 * (1 + u ⬝ᵥ v))

/-- The positive-real unit lift of the short rotation from the direction of
`p` to the direction of `q`, on nonzero inputs with nonnegative pair dot. -/
def shortestSpin (p q : Fin 3 → ℝ) : ℍ[ℝ] :=
  (alignedNorm (direction p) (direction q))⁻¹ • aligned (direction p) (direction q)

/-- The positive conversion factor from the unit lift to the upstream edge. -/
def edgeScale (p q : Fin 3 → ℝ) : ℝ :=
  (rayNorm p * rayNorm q) * alignedNorm (direction p) (direction q)

private theorem rayNorm_sq (p : Fin 3 → ℝ) : rayNorm p ^ 2 = p ⬝ᵥ p := by
  unfold rayNorm
  apply Real.sq_sqrt
  rw [vec3_dotProduct]
  exact add_nonneg (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (mul_self_nonneg _)

private theorem rayNorm_pos {p : Fin 3 → ℝ} (hp : p ≠ 0) : 0 < rayNorm p := by
  have hn : rayNorm p ≠ 0 := by
    intro h
    exact hp (dotProduct_self_eq_zero.mp (by rw [← rayNorm_sq, h, zero_pow two_ne_zero]))
  exact lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hn)

private theorem direction_dot (p q : Fin 3 → ℝ) :
    direction p ⬝ᵥ direction q = (rayNorm p * rayNorm q)⁻¹ * (p ⬝ᵥ q) := by
  rw [direction, direction, smul_dotProduct, dotProduct_smul]
  simp only [smul_eq_mul, _root_.mul_inv_rev]
  ring

/-- The direction of a nonzero ray has Euclidean length one. -/
theorem direction_unit {p : Fin 3 → ℝ} (hp : p ≠ 0) :
    direction p ⬝ᵥ direction p = 1 := by
  rw [direction_dot, ← rayNorm_sq, sq, inv_mul_cancel₀]
  exact mul_ne_zero (rayNorm_pos hp).ne' (rayNorm_pos hp).ne'

private theorem direction_dot_nonneg {p q : Fin 3 → ℝ} (hpq : 0 ≤ p ⬝ᵥ q) :
    0 ≤ direction p ⬝ᵥ direction q := by
  rw [direction_dot]
  exact mul_nonneg (inv_nonneg.mpr (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))) hpq

private theorem alignedNorm_pos {u v : Fin 3 → ℝ} (huv : 0 ≤ u ⬝ᵥ v) :
    0 < alignedNorm u v := by
  unfold alignedNorm
  positivity

private theorem alignedNorm_sq {u v : Fin 3 → ℝ} (huv : 0 ≤ u ⬝ᵥ v) :
    alignedNorm u v ^ 2 = 2 * (1 + u ⬝ᵥ v) := by
  unfold alignedNorm
  apply Real.sq_sqrt
  positivity

/-- The exact upstream directed factor is a positive multiple of the unit lift. -/
theorem edge_eq_pos_smul_shortestSpin {p q : Fin 3 → ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hpq : 0 ≤ p ⬝ᵥ q) :
    0 < edgeScale p q ∧ edge p q = edgeScale p q • shortestSpin p q := by
  have hp' := rayNorm_pos hp
  have hq' := rayNorm_pos hq
  have hlen := mul_pos hp' hq'
  have hN := alignedNorm_pos (direction_dot_nonneg hpq)
  refine ⟨mul_pos hlen hN, ?_⟩
  rw [edgeScale, shortestSpin, smul_smul, mul_assoc, mul_inv_cancel₀ hN.ne', mul_one,
    aligned_coords]
  have hcross :
      direction p ⨯₃ direction q = (rayNorm p * rayNorm q)⁻¹ • (p ⨯₃ q) := by
    rw [direction, direction, map_smul, map_smul crossProduct, LinearMap.smul_apply,
      smul_smul, _root_.mul_inv_rev]
  have hsqrt :
      Real.sqrt ((p ⬝ᵥ p) * (q ⬝ᵥ q)) = rayNorm p * rayNorm q := by
    rw [← rayNorm_sq p, ← rayNorm_sq q, ← mul_pow, Real.sqrt_sq hlen.le]
  have hcancel (x : ℝ) :
      (rayNorm p * rayNorm q) * ((rayNorm p * rayNorm q)⁻¹ * x) = x := by
    rw [← mul_assoc, mul_inv_cancel₀ hlen.ne', one_mul]
  apply Quaternion.ext
  · change Real.sqrt ((p ⬝ᵥ p) * (q ⬝ᵥ q)) + p ⬝ᵥ q =
      (rayNorm p * rayNorm q) * (1 + direction p ⬝ᵥ direction q)
    rw [hsqrt, direction_dot, mul_add, mul_one, hcancel]
  all_goals
    simp only [edge, hcross, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      Pi.smul_apply, smul_eq_mul, hcancel]

private theorem pure_sq (u : Fin 3 → ℝ) (hu : u ⬝ᵥ u = 1) :
    pure u * pure u = -1 := by
  have hre : (pure u * pure u).re = -(u ⬝ᵥ u) := by
    simp [pure, vec3_dotProduct]
    ring
  apply Quaternion.ext
  · simpa [hu] using hre
  all_goals simp [pure, mul_comm]

private theorem aligned_intertwines {u v : Fin 3 → ℝ}
    (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    aligned u v * pure u = pure v * aligned u v := by
  unfold aligned
  rw [sub_mul, mul_sub, one_mul, mul_one, mul_assoc, pure_sq u hu, ← mul_assoc,
    pure_sq v hv, mul_neg, neg_mul, mul_one, one_mul, sub_neg_eq_add, sub_neg_eq_add, add_comm]

private theorem aligned_normSq {u v : Fin 3 → ℝ} (hu : u ⬝ᵥ u = 1) (hv : v ⬝ᵥ v = 1) :
    Quaternion.normSq (aligned u v) = 2 * (1 + u ⬝ᵥ v) := by
  have hcross := cross_dot_cross u v u v
  rw [hu, hv, dotProduct_comm v u] at hcross
  rw [vec3_dotProduct] at hcross
  rw [aligned_coords, Quaternion.normSq_def']
  dsimp only
  linear_combination hcross

private theorem re_mul_comm (a b : ℍ[ℝ]) : (a * b).re = (b * a).re := by
  simp only [Quaternion.re_mul]
  ring

/-- The scalar projection onto the aligned direction is twice the real part
of every intertwiner, by cyclicity of the real part. -/
private theorem twice_re_eq_projection {u v : Fin 3 → ℝ} {s : ℍ[ℝ]}
    (hv : v ⬝ᵥ v = 1) (hs : s * pure u = pure v * s) :
    (s * star (aligned u v)).re = 2 * s.re := by
  have pure_star (x : Fin 3 → ℝ) : star (pure x) = -pure x :=
    Quaternion.star_eq_neg.mpr rfl
  have hterm : (s * (pure u * pure v)).re = -s.re := calc
    _ = ((pure v * s) * pure v).re := by rw [← mul_assoc, hs]
    _ = (pure v * (pure v * s)).re := re_mul_comm _ _
    _ = -s.re := by rw [← mul_assoc, pure_sq v hv, neg_mul, one_mul, Quaternion.re_neg]
  rw [aligned, star_sub, star_one, star_mul, pure_star, pure_star, neg_mul_neg, mul_sub, mul_one,
    Quaternion.re_sub, hterm]
  ring

/-- Unit norm, positive real part, directed conjugation, and oriented axis
for the chosen lift. Its exact principal angle is the angle between the
directions, and every unit quaternion with the same endpoint action has
weakly larger principal angle. In the coincident-direction case the
imaginary vector and the rotation angle are both zero. -/
theorem shortestSpin_spec {p q : Fin 3 → ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hpq : 0 ≤ p ⬝ᵥ q) :
    let u := direction p
    let v := direction q
    let r := shortestSpin p q
    Quaternion.normSq r = 1 ∧ 0 < r.re ∧
      r * pure u * star r = pure v ∧
      (∃ k : ℝ, 0 < k ∧ imaginary r = k • (u ⨯₃ v)) ∧
      principalAngle r = Real.arccos (u ⬝ᵥ v) ∧
      ∀ s : ℍ[ℝ], Quaternion.normSq s = 1 → s * pure u * star s = pure v →
        principalAngle r ≤ principalAngle s := by
  dsimp only
  let u := direction p
  let v := direction q
  let r := shortestSpin p q
  let N := alignedNorm u v
  have hu := direction_unit hp
  have hv := direction_unit hq
  have hd := direction_dot_nonneg hpq
  have hN : 0 < N := alignedNorm_pos hd
  have hNsq : N ^ 2 = 2 * (1 + u ⬝ᵥ v) := alignedNorm_sq hd
  have hm : Quaternion.normSq (aligned u v) = N ^ 2 :=
    (aligned_normSq hu hv).trans hNsq.symm
  have hr : r = N⁻¹ • aligned u v := rfl
  have hrunit : Quaternion.normSq r = 1 := by
    rw [hr, Quaternion.normSq_smul, hm, ← mul_pow, inv_mul_cancel₀ hN.ne', one_pow]
  have hrre : r.re = N / 2 := by
    rw [hr, aligned_coords, Quaternion.re_smul, smul_eq_mul]
    apply (eq_div_iff two_ne_zero).2
    calc
      N⁻¹ * (1 + u ⬝ᵥ v) * 2 = N⁻¹ * N ^ 2 := by rw [hNsq]; ring
      _ = N := by rw [sq, ← mul_assoc, inv_mul_cancel₀ hN.ne', one_mul]
  have hrpos : 0 < r.re := hrre ▸ (div_pos hN two_pos : 0 < N / 2)
  have hconj : r * pure u * star r = pure v := by
    have hinter : r * pure u = pure v * r := by
      rw [hr, Algebra.smul_mul_assoc, Algebra.mul_smul_comm, aligned_intertwines hu hv]
    rw [hinter, mul_assoc, Quaternion.self_mul_star, hrunit, Quaternion.coe_one, mul_one]
  have haxis : imaginary r = N⁻¹ • (u ⨯₃ v) := by
    rw [hr, aligned_coords]
    funext i
    fin_cases i <;> rfl
  refine ⟨hrunit, hrpos, hconj, ⟨N⁻¹, inv_pos.mpr hN, haxis⟩, ?_, ?_⟩
  · symm
    apply Real.arccos_eq_of_eq_cos (principalAngle_mem_Icc r).1 (principalAngle_mem_Icc r).2
    rw [cos_principalAngle r hrunit, hrre]
    nlinarith [hNsq]
  · intro s hsu hsc
    have hinter : s * pure u = pure v * s := by
      rw [← hsc, mul_assoc, Quaternion.star_mul_self, hsu, Quaternion.coe_one, mul_one]
    have hnorm : Quaternion.normSq (s * star (aligned u v)) = N ^ 2 := by
      rw [map_mul, hsu, Quaternion.normSq_star, hm, one_mul]
    have hbound := re_sq_le_normSq (s * star (aligned u v))
    rw [twice_re_eq_projection hv hinter, hnorm, mul_pow, ← sq_abs s.re] at hbound
    have habs : |s.re| ≤ r.re := by
      rw [hrre]
      nlinarith [abs_nonneg s.re]
    unfold principalAngle
    rw [abs_of_pos hrpos]
    exact mul_le_mul_of_nonneg_left (Real.arccos_le_arccos habs) two_pos.le

/-- Crossing the oriented axis vector with the starting direction gives a
positive multiple of the projection of the destination onto the starting
tangent plane. This identifies the forward short-arc tangent direction. -/
theorem shortestSpin_axis_tangent {p q : Fin 3 → ℝ} (hp : p ≠ 0) (hq : q ≠ 0)
    (hpq : 0 ≤ p ⬝ᵥ q) :
    let u := direction p
    let v := direction q
    ∃ k : ℝ, 0 < k ∧ imaginary (shortestSpin p q) ⨯₃ u =
      k • (v - (u ⬝ᵥ v) • u) := by
  dsimp only
  obtain ⟨k, hk, haxis⟩ := (shortestSpin_spec hp hq hpq).2.2.2.1
  refine ⟨k, hk, ?_⟩
  rw [haxis, map_smul, LinearMap.smul_apply, cross_cross_eq_smul_sub_smul, direction_unit hp,
    one_smul, dotProduct_comm (direction q) (direction p)]

/-- The ordered product of the three positive-real unit edge lifts.
The edge from `a` to `b` acts first, so its factor is rightmost. -/
def shortestBoundary (a b c : Fin 3 → ℝ) : ℍ[ℝ] :=
  shortestSpin c a * (shortestSpin b c * shortestSpin a b)

theorem shortestBoundary_normSq {a b c : Fin 3 → ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : 0 ≤ a ⬝ᵥ b) (hbc : 0 ≤ b ⬝ᵥ c) (hca : 0 ≤ c ⬝ᵥ a) :
    Quaternion.normSq (shortestBoundary a b c) = 1 := by
  simp only [shortestBoundary, map_mul, (shortestSpin_spec ha hb hab).1,
    (shortestSpin_spec hb hc hbc).1, (shortestSpin_spec hc ha hca).1, mul_one]

/-- The upstream boundary and the ordered unit product lie on the same
positive ray in the Hamilton quaternion algebra. -/
theorem boundary_eq_pos_smul_shortestBoundary {a b c : Fin 3 → ℝ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : 0 ≤ a ⬝ᵥ b) (hbc : 0 ≤ b ⬝ᵥ c) (hca : 0 ≤ c ⬝ᵥ a) :
    ∃ k : ℝ, 0 < k ∧ boundary a b c = k • shortestBoundary a b c := by
  obtain ⟨kAB, hAB⟩ := edge_eq_pos_smul_shortestSpin ha hb hab
  obtain ⟨kBC, hBC⟩ := edge_eq_pos_smul_shortestSpin hb hc hbc
  obtain ⟨kCA, hCA⟩ := edge_eq_pos_smul_shortestSpin hc ha hca
  refine ⟨edgeScale c a * (edgeScale b c * edgeScale a b),
    mul_pos kCA (mul_pos kBC kAB), ?_⟩
  simp only [boundary, shortestBoundary, hAB, hBC, hCA, Algebra.smul_mul_assoc,
    Algebra.mul_smul_comm, smul_smul]
  congr 1
  ring

private theorem projective_coefficients_smul (F : IntermediateField ℚ ℝ)
    (r : ℍ[ℝ]) {k : ℝ} (hk : k ≠ 0) :
    HasProjectiveCoefficients F (k • r) ↔ HasProjectiveCoefficients F r := by
  have hzero : k • r ≠ 0 ↔ r ≠ 0 := by simp [hk]
  rw [HasProjectiveCoefficients, HasProjectiveCoefficients, hzero, and_congr_right_iff]
  intro _
  constructor
  · rintro ⟨l, hl, hcoords⟩
    exact ⟨l * k, mul_ne_zero hl hk, by simpa only [smul_smul] using hcoords⟩
  · rintro ⟨l, hl, hcoords⟩
    exact ⟨l / k, div_ne_zero hl hk, by rwa [smul_smul, div_mul_cancel₀ _ hk]⟩

/-- Positive normalization preserves projective representability over every
real intermediate field, even when the normalization factors leave that field. -/
theorem boundary_coefficients_iff_shortestBoundary (F : IntermediateField ℚ ℝ)
    {a b c : Fin 3 → ℝ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hab : 0 ≤ a ⬝ᵥ b) (hbc : 0 ≤ b ⬝ᵥ c) (hca : 0 ≤ c ⬝ᵥ a) :
    HasProjectiveCoefficients F (boundary a b c) ↔
      HasProjectiveCoefficients F (shortestBoundary a b c) := by
  obtain ⟨k, hk, h⟩ := boundary_eq_pos_smul_shortestBoundary ha hb hc hab hbc hca
  rw [h, projective_coefficients_smul F _ hk.ne']

open OctantEdgeSumFrame OctantFrameProjectiveFields

/-- The real ray coordinates of an octant frame vertex. -/
def frameVertex (v : Vertex) : Fin 3 → ℝ :=
  realVector (![v.x, v.y, v.z] : Fin 3 → ℚ)

/-- The normalized shortest-rotation boundary of a frame face. -/
def frameShortestBoundary (t : Triangle) : ℍ[ℝ] :=
  shortestBoundary (frameVertex t.a) (frameVertex t.b) (frameVertex t.c)

private theorem frameVertex_dot (a b : Vertex) :
    frameVertex a ⬝ᵥ frameVertex b = (a.dot b : ℝ) := by
  simp [frameVertex, realVector, Vertex.dot, vec3_dotProduct]

private theorem dot_add_left (p q r : Vertex) : (p.add q).dot r = p.dot r + q.dot r := by
  simp [Vertex.add, Vertex.dot]
  ring
private theorem dot_add_right (p q r : Vertex) : p.dot (q.add r) = p.dot q + p.dot r := by
  simp [Vertex.add, Vertex.dot]
  ring
private theorem child_self_pos (t : Triangle) (ha : 0 < t.a.dot t.a) (hb : 0 < t.b.dot t.b)
    (hc : 0 < t.c.dot t.c) {s : Triangle} (hs : s ∈ split t) :
    (0 < s.a.dot s.a ∧ 0 < s.b.dot s.b ∧ 0 < s.c.dot s.c) ∧
      (0 < s.a.dot s.b ∧ 0 < s.b.dot s.c ∧ 0 < s.c.dot s.a) := by
  simp only [split, centralChild, List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl | rfl | rfl <;>
    simp only [dot_add_left, dot_add_right] <;>
    exact ⟨⟨by omega, by omega, by omega⟩, ⟨by omega, by omega, by omega⟩⟩

/-- All directed edges of every canonical frame face have strictly positive pair dot. -/
theorem frame_edge_dots_pos {t : Triangle} (ht : t ∈ frame) :
    0 < frameVertex t.a ⬝ᵥ frameVertex t.b ∧
    0 < frameVertex t.b ⬝ᵥ frameVertex t.c ∧
    0 < frameVertex t.c ⬝ᵥ frameVertex t.a := by
  simp only [frameVertex_dot, Nat.cast_pos]
  obtain ⟨s, hs, hst⟩ := List.mem_flatMap.mp ht
  obtain ⟨r, hr, hrs⟩ := List.mem_flatMap.mp hs
  obtain ⟨z, hz, hzr⟩ := List.mem_flatMap.mp hr
  obtain rfl : z = root := List.mem_singleton.mp hz
  obtain ⟨⟨ha, hb, hc⟩, _⟩ := child_self_pos root (by decide) (by decide) (by decide) hzr
  obtain ⟨⟨ha', hb', hc'⟩, _⟩ := child_self_pos r ha hb hc hrs
  exact (child_self_pos s ha' hb' hc' hst).2

/-- Each actual frame boundary product differs from its ordered shortest
unit lifts by a positive scalar. -/
theorem hamiltonBoundary_eq_pos_smul_frameShortestBoundary {t : Triangle} (ht : t ∈ frame) :
    ∃ k : ℝ, 0 < k ∧ hamiltonBoundary t = k • frameShortestBoundary t := by
  obtain ⟨hab, hbc, hca⟩ := frame_edge_dots_pos ht
  have ne_zero_of_dot_pos {a b : Fin 3 → ℝ} (h : 0 < a ⬝ᵥ b) : a ≠ 0 := by
    intro ha
    simp [ha] at h
  exact boundary_eq_pos_smul_shortestBoundary (ne_zero_of_dot_pos hab) (ne_zero_of_dot_pos hbc)
    (ne_zero_of_dot_pos hca) hab.le hbc.le hca.le

private theorem frame_coefficients_iff (F : IntermediateField ℚ ℝ) {t : Triangle}
    (ht : t ∈ frame) :
    HasProjectiveCoefficients F (hamiltonBoundary t) ↔
      HasProjectiveCoefficients F (frameShortestBoundary t) := by
  obtain ⟨k, hk, h⟩ := hamiltonBoundary_eq_pos_smul_frameShortestBoundary ht
  rw [h, projective_coefficients_smul F _ hk.ne']

/-- The least projective fields of the ordered shortest-rotation products,
with face counts listed in degree order 1, 2, 4. -/
theorem frame_shortestBoundary_field_histogram :
    (∀ t ∈ frame, ∀ F : IntermediateField ℚ ℝ,
      faceField t ≤ F ↔ HasProjectiveCoefficients F (frameShortestBoundary t)) ∧
    frame.length = 64 ∧
    ([1, 2, 4].map fun d =>
      (frame.filter fun t => Module.finrank ℚ (faceField t) == d).length) = [1, 21, 42] := by
  obtain ⟨hfield, hcount⟩ := projective_field_histogram
  exact ⟨fun t ht F => (hfield t ht F).trans (frame_coefficients_iff F ht), hcount⟩

/-- The least common real projective field of the normalized shortest
boundaries of the canonical frame is the six-prime field of degree 64. -/
theorem frame_common_shortestBoundary_field :
    (∀ F : IntermediateField ℚ ℝ, sixPrimeField ≤ F ↔
      ∀ t ∈ frame, HasProjectiveCoefficients F (frameShortestBoundary t)) ∧
    Module.finrank ℚ sixPrimeField = 64 := by
  obtain ⟨hfield, hdegree⟩ := common_projective_field
  refine ⟨fun F => (hfield F).trans ?_, hdegree⟩
  exact ⟨fun h t ht => (frame_coefficients_iff F ht).mp (h t ht),
    fun h t ht => (frame_coefficients_iff F ht).mpr (h t ht)⟩

end

end D5.S3.Geometry.UnitQuaternions.OrientedShortestEdgeSpin
