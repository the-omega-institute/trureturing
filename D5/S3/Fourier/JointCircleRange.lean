/- GID: D5/S3/Fourier/JointCircleRange
   generality: G
   mirror-B: D5/B/S3/Fourier/JointCircleRange
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Weighted Fourier range and minimum transfer energy for joint circle coboundaries. -/

module

public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Group.Integral
import OmegaBuild.Commands

/-! Actual normalized circle functions, translations, and joint Fourier rows. -/

compile_only_with_mathlib

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open MeasureTheory
open scoped BigOperators ComplexConjugate

namespace D5.S3.Fourier.JointCircleRange

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

/-- The complex square-integrable space for probability Haar measure on the unit circle. -/
abbrev H := Lp ℂ 2 (AddCircle.haarAddCircle (T := 1))

/-- Actual negative translation, defined on almost-everywhere equivalence classes. -/
def translate (t : ℝ) : H →ₗᵢ[ℂ] H :=
  Lp.compMeasurePreservingₗᵢ ℂ (fun x : AddCircle (1 : ℝ) => x - (t : AddCircle (1 : ℝ)))
    (measurePreserving_sub_right AddCircle.haarAddCircle _)

/-- The normalized integral Fourier coefficient. -/
def coeff (f : H) (n : ℤ) : ℂ :=
  (_root_.fourierBasis (T := (1 : ℝ))).repr f n

/-- The negative-translation defect of one Fourier character. -/
def symbol (t : ℝ) (n : ℤ) : ℂ :=
  Complex.exp (-2 * Real.pi * Complex.I * n * t) - 1

variable {J : Type*} [Fintype J]

/-- One joint operator acting on a family of actual circle functions. -/
def joint (theta : J → ℝ) (f : J → H) : H := ∑ j, (translate (theta j) (f j) - f j)

/-- Total squared transfer norm. -/
def energy (f : J → H) : ℝ := ∑ j, ‖f j‖ ^ 2

/-- Squared length of a Fourier row, including the zero row. -/
def divisor (theta : J → ℝ) (n : ℤ) : ℝ := ∑ j, ‖symbol (theta j) n‖ ^ 2

end D5.S3.Fourier.JointCircleRange
