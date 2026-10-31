/- GID: D5/S3/VertexAlgebra/SourceBPZ/ThetaGradeRepresentation
   generality: I
   mirror-B: D5/B/S3/VertexAlgebra/SourceBPZ/ThetaGradeRepresentation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.RepresentationTheory.Character]
   utility: none
   digest: The order-two lattice reflection acts on every finite grade as a genuine representation, exposing theta-intertwiners as representation invariants. -/

import D5.S3.VertexAlgebra.SourceBPZ.ThetaGradeIntertwiner
import Mathlib.RepresentationTheory.Character
import Mathlib.Tactic

set_option autoImplicit false
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace D5.S3.VertexAlgebra.SourceBPZ.ThetaGradeRepresentation

open D5.S3.VertexAlgebra.SourceBPZ
open LatticeGeneratingFieldLocality LatticePositiveEnergy LatticeInvolution
open ThetaReflectionAction
open ThetaGradeTraceSplit
open ThetaGradeIntertwiner
open Representation

@[simp] theorem gradeTheta_sq (D : LatticeData) (n : ℤ) (x : grade D n) :
    gradeTheta D n (gradeTheta D n x) = x := by
  apply Subtype.ext
  simpa only [gradeTheta_val] using theta_involutive D x.1

def gradeThetaRepresentation (D : LatticeData) (n : ℤ) :
    Representation ℂ (Additive ReflectionGroup) (grade D n) where
  toFun g :=
    if Additive.toMul g = 0 then LinearMap.id else gradeTheta D n
  map_one' := by
    apply LinearMap.ext
    intro x
    simp
  map_mul' g h := by
    rcases g with ⟨g⟩
    rcases h with ⟨h⟩
    fin_cases g <;> fin_cases h <;>
      apply LinearMap.ext <;> intro x <;>
        simp [gradeThetaRepresentation, Module.End.mul_eq_comp]

def thetaHomRepresentation (D : LatticeData) (m n : ℤ) :
    Representation ℂ (Additive ReflectionGroup)
      (grade D m →ₗ[ℂ] grade D n) :=
  Representation.linHom (gradeThetaRepresentation D m) (gradeThetaRepresentation D n)

theorem thetaIntertwiner_eq_invariants (D : LatticeData) (m n : ℤ) :
    thetaIntertwiner D m n = Representation.invariants (thetaHomRepresentation D m n) := by
  ext F
  constructor
  · intro hF
    rw [Representation.mem_invariants]
    have hconj :
        ((gradeTheta D n).comp F).comp (gradeTheta D m) = F := by
      calc
        ((gradeTheta D n).comp F).comp (gradeTheta D m) =
            (F.comp (gradeTheta D m)).comp (gradeTheta D m) := by
              rw [hF]
        _ = F := by
          apply LinearMap.ext
          intro x
          simp [LinearMap.comp_apply, gradeTheta_sq]
    intro g
    rcases g with ⟨g⟩
    fin_cases g
    · simp [thetaHomRepresentation, gradeThetaRepresentation]
    · simpa [thetaHomRepresentation, Representation.linHom,
        gradeThetaRepresentation, LinearMap.comp_apply] using hconj
  · intro hF
    have hconj := (Representation.mem_invariants F).mp hF
      (⟨1⟩ : Additive ReflectionGroup)
    have hconj' :
        ((gradeTheta D n).comp F).comp (gradeTheta D m) = F := by
      simpa [thetaHomRepresentation, Representation.linHom,
        gradeThetaRepresentation, LinearMap.comp_apply] using hconj
    change (gradeTheta D n).comp F = F.comp (gradeTheta D m)
    apply LinearMap.ext
    intro x
    have hx := congrArg (fun q : grade D m →ₗ[ℂ] grade D n => q (gradeTheta D m x)) hconj'
    simpa [LinearMap.comp_apply, gradeTheta_sq] using hx

theorem thetaHom_character_average_finrank (D : LatticeData) (m n : ℤ)
    (hD : Matrix.PosDef (D.G.map (Int.cast : ℤ → ℝ))) :
    (Nat.card (Additive ReflectionGroup) : ℂ)⁻¹ *
        ∑ g : Additive ReflectionGroup,
          (thetaHomRepresentation D m n).character g =
      (Module.finrank ℂ (thetaIntertwiner D m n) : ℂ) := by
  letI : FiniteDimensional ℂ (grade D m) := grade_finiteDimensional D hD m
  letI : FiniteDimensional ℂ (grade D n) := grade_finiteDimensional D hD n
  letI : Invertible (Nat.card (Additive ReflectionGroup) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [Representation.card_inv_mul_sum_char_eq_finrank]
  rw [thetaIntertwiner_eq_invariants D m n]

end D5.S3.VertexAlgebra.SourceBPZ.ThetaGradeRepresentation
