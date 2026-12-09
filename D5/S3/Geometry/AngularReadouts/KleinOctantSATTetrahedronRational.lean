/- GID: D5/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronRational
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/KleinOctantSATTetrahedronRational
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A rational vertex certificate forces the Gram determinant to be a rational square. Along the entire right tetrahedral similarity family rational coordinates exist exactly at rational-square squared-length scales. -/
import D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronGram

namespace D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronRational
set_option autoImplicit false

open KleinOctantSATTetrahedronMetric KleinOctantSATTetrahedronGram Matrix
open KleinOctantSATCoordinateClearing

def scale {K : Type*} [CommRing K] (a : K) : Lengths K := ![a,a,a,2*a,2*a,2*a]

theorem volume_square {K : Type*} [CommRing K] (D : Spokes K) :
    third (doubled (squared D))=8*(Matrix.of D).det^2 := by
  rw [third_det,doubled_squared,Matrix.det_smul,Matrix.det_mul,Matrix.det_transpose,Fintype.card_fin]
  ring

theorem nondegenerate_iff (L : Lengths ℝ) :
    (∃ D : Spokes ℝ, squared D=L ∧ (Matrix.of D).det≠0) ↔ admissible L ∧ 0<third (doubled L) := by
  constructor
  · rintro ⟨D,rfl,h⟩
    refine ⟨(real_iff _).mp ⟨D,rfl⟩,?_⟩
    rw [volume_square]
    positivity
  · rintro ⟨h,pos⟩
    obtain ⟨D,rfl⟩ := (real_iff _).mpr h
    refine ⟨D,rfl,fun z => ?_⟩
    simp [volume_square,z] at pos

theorem square_necessary {L : Lengths ℚ} (h : ∃ D : Spokes ℚ, squared D=L) :
    IsSquare (third (doubled L)/8) := by
  obtain ⟨D,rfl⟩ := h
  refine ⟨(Matrix.of D).det,?_⟩
  rw [volume_square]
  ring

theorem scale_det (a : ℚ) : third (doubled (scale a))=8*a^3 := by
  simp [third,doubled,scale]
  ring

def axes {K : Type*} [CommRing K] (r : K) : Spokes K := ![![r,0,0],![0,r,0],![0,0,r]]

theorem axes_lengths {K : Type*} [CommRing K] (r : K) : squared (axes r)=scale (r*r) := by
  funext k
  fin_cases k <;> simp [squared,axes,scale,pair,Fin.sum_univ_three] <;> ring

theorem rational_scale (a : ℚ) : (∃ D : Spokes ℚ, squared D=scale a) ↔ IsSquare a := by
  constructor
  · rintro ⟨D,h⟩
    have v := volume_square D
    rw [h,scale_det] at v
    by_cases z : a=0
    · simp [z]
    · refine ⟨(Matrix.of D).det/a,?_⟩
      field_simp
      nlinarith
  · rintro ⟨r,rfl⟩
    exact ⟨axes r,axes_lengths r⟩

theorem real_scale {a : ℝ} (h : 0≤a) : ∃ D : Spokes ℝ, squared D=scale a :=
  ⟨axes (Real.sqrt a),by rw [axes_lengths,Real.mul_self_sqrt h]⟩

theorem scale_two_separates :
    (∃ D : Spokes ℝ, squared D=scale 2) ∧ ¬∃ D : Spokes ℚ, squared D=scale 2 := by
  refine ⟨real_scale (by norm_num),?_⟩
  rw [rational_scale]
  norm_num


end D5.S3.Geometry.AngularReadouts.KleinOctantSATTetrahedronRational
