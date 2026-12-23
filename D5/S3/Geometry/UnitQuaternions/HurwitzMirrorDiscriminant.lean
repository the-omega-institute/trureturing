/- GID: D5/S3/Geometry/UnitQuaternions/HurwitzMirrorDiscriminant
   generality: G
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/HurwitzMirrorDiscriminant
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The short-root discriminant vanishes exactly when conjugation preserves the native orbit. -/

import D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment
import Mathlib.Tactic

/-! The discriminant for mirror coincidences of the native Hurwitz action. -/

noncomputable section

open scoped Quaternion BigOperators

namespace D5.S3.Geometry.UnitQuaternions.HurwitzMirrorDiscriminant

open HurwitzEndpointMoment (unit sign run)

private def axialI : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
private def axialJ : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
private def axialK : ℍ[ℝ] := ⟨0, 0, 0, 1⟩

/-- One representative of each of the twelve Hurwitz unit lines. -/
def reference : Fin 12 → ℍ[ℝ] :=
  ![1, axialI, axialJ, axialK,
    unit (false, false, false), unit (false, false, true),
    unit (false, true, false), unit (false, true, true),
    unit (true, false, false), unit (true, false, true),
    unit (true, true, false), unit (true, true, true)]

/-- The 24 signed Hurwitz units. -/
def IsHurwitz (h : ℍ[ℝ]) : Prop :=
  ∃ i, h = reference i ∨ h = -reference i

/-- The real coordinate dot product on quaternion space. -/
def dot (h q : ℍ[ℝ]) : ℝ :=
  h.re * q.re + h.imI * q.imI + h.imJ * q.imJ + h.imK * q.imK

/-- The degree-twelve short-root discriminant with integer coefficient normalization. -/
def discriminant (q : ℍ[ℝ]) : ℝ :=
  let w := q.re
  let x := q.imI
  let y := q.imJ
  let z := q.imK
  w * x * y * z *
    (w - x - y - z) * (w - x - y + z) *
    (w - x + y - z) * (w - x + y + z) *
    (w + x - y - z) * (w + x - y + z) *
    (w + x + y - z) * (w + x + y + z)

private theorem factorization (q : ℍ[ℝ]) :
    discriminant q = 256 * ∏ i : Fin 12, dot (reference i) q := by
  simp [discriminant, Fin.prod_univ_succ, dot, reference, axialI, axialJ, axialK, unit, sign]
  ring

theorem discriminant_star (q : ℍ[ℝ]) : discriminant (star q) = -discriminant q := by
  simp [discriminant, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
    Quaternion.imK_star]
  ring

private theorem discriminant_neg (q : ℍ[ℝ]) : discriminant (-q) = discriminant q := by
  simp [discriminant]
  ring

private theorem left_reference (i : Fin 12) (q : ℍ[ℝ]) :
    discriminant (reference i * q) = discriminant q := by
  fin_cases i <;>
    simp [discriminant, reference, axialI, axialJ, axialK, unit, sign,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;> ring

private theorem left_preserves (h q : ℍ[ℝ]) (hh : IsHurwitz h) :
    discriminant (h * q) = discriminant q := by
  obtain ⟨i, rfl | rfl⟩ := hh
  · exact left_reference i q
  · rw [neg_mul, discriminant_neg, left_reference]

theorem twoSided_preserves (a b q : ℍ[ℝ]) (ha : IsHurwitz a) (hb : IsHurwitz b) :
    discriminant (a * q * star b) = discriminant q := by
  calc
    discriminant (a * q * star b) = -discriminant (star (a * q * star b)) := by
      rw [discriminant_star, neg_neg]
    _ = -discriminant (b * star (a * q)) := by rw [star_mul, star_star]
    _ = -discriminant (star (a * q)) := by rw [left_preserves _ _ hb]
    _ = discriminant (a * q) := by rw [discriminant_star, neg_neg]
    _ = discriminant q := left_preserves _ _ ha

private theorem address_isHurwitz (a : HurwitzEndpointMoment.Address) : IsHurwitz (unit a) := by
  rcases a with ⟨i,j,k⟩
  cases i <;> cases j <;> cases k
  · exact ⟨4, Or.inl rfl⟩
  · exact ⟨5, Or.inl rfl⟩
  · exact ⟨6, Or.inl rfl⟩
  · exact ⟨7, Or.inl rfl⟩
  · exact ⟨8, Or.inl rfl⟩
  · exact ⟨9, Or.inl rfl⟩
  · exact ⟨10, Or.inl rfl⟩
  · exact ⟨11, Or.inl rfl⟩

theorem native_word_preserves (word : List HurwitzEndpointMoment.Gate) (q : ℍ[ℝ]) :
    discriminant (run word q) = discriminant q := by
  induction word generalizing q with
  | nil => rfl
  | cons g word ih =>
    exact (ih _).trans (twoSided_preserves _ _ _ (address_isHurwitz _) (address_isHurwitz _))

private theorem reference_unit (i : Fin 12) : dot (reference i) (reference i) = 1 := by
  fin_cases i <;> norm_num [dot, reference, axialI, axialJ, axialK, unit, sign]

private theorem reflected (h q : ℍ[ℝ]) :
    (-h) * star q * h = dot h h • q - (2 * dot h q) • h := by
  ext <;>
    simp [dot, Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
      Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
      Quaternion.re_smul, Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      smul_eq_mul] <;> ring

private theorem star_reference_isHurwitz (i : Fin 12) : IsHurwitz (star (reference i)) := by
  fin_cases i
  · exact ⟨0, Or.inl (by ext <;> norm_num [reference])⟩
  · exact ⟨1, Or.inr (by ext <;> norm_num [reference, axialI])⟩
  · exact ⟨2, Or.inr (by ext <;> norm_num [reference, axialJ])⟩
  · exact ⟨3, Or.inr (by ext <;> norm_num [reference, axialK])⟩
  · exact ⟨11, Or.inl (by ext <;> norm_num [reference, unit, sign])⟩
  · exact ⟨10, Or.inl (by ext <;> norm_num [reference, unit, sign])⟩
  · exact ⟨9, Or.inl (by ext <;> norm_num [reference, unit, sign])⟩
  · exact ⟨8, Or.inl (by ext <;> norm_num [reference, unit, sign])⟩
  · exact ⟨7, Or.inl (by ext <;> norm_num [reference, unit, sign])⟩
  · exact ⟨6, Or.inl (by ext <;> norm_num [reference, unit, sign])⟩
  · exact ⟨5, Or.inl (by ext <;> norm_num [reference, unit, sign])⟩
  · exact ⟨4, Or.inl (by ext <;> norm_num [reference, unit, sign])⟩

/-- The mirror lies in the same bilateral Hurwitz orbit exactly on a short-root mirror. -/
theorem mirror_orbit_iff (q : ℍ[ℝ]) :
    (∃ a b, IsHurwitz a ∧ IsHurwitz b ∧ q = a * star q * star b) ↔ discriminant q = 0 := by
  constructor
  · rintro ⟨a, b, ha, hb, he⟩
    have hp : discriminant q = discriminant (star q) :=
      (congrArg discriminant he).trans (twoSided_preserves _ _ _ ha hb)
    rw [discriminant_star] at hp
    linarith
  · intro hq
    rw [factorization, mul_eq_zero] at hq
    have hp := hq.resolve_left (by norm_num)
    obtain ⟨i, -, hi⟩ := Finset.prod_eq_zero_iff.mp hp
    refine ⟨-reference i, star (reference i), ⟨i, Or.inr rfl⟩, star_reference_isHurwitz i, ?_⟩
    rw [star_star, reflected, reference_unit, hi]
    simp

end D5.S3.Geometry.UnitQuaternions.HurwitzMirrorDiscriminant
