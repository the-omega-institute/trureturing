/- GID: D5/S3/Midline/Cayley/TwistedCycleSampleRefutation
   generality: I
   mirror-B: D5/B/S3/Midline/Cayley/TwistedCycleSampleRefutation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Midline/Cayley/TwistedCycleSampleRefutation.claim; result=D5/S3/Midline/Cayley/TwistedCycleSampleRefutation.result; claim=D5/S3/Midline/Cayley/TwistedCycleSampleRefutation.claim
   digest: A boundary phase changes the inverse trace while two regular real samples and a fixed compression agree. -/

module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# A boundary phase invisible to two ordinary resolvent samples

Positive definite three-dimensional operators can have the same principal
compression, trace and second trace moment, and the same ordinary resolvent
trace at two distinct regular real shifts, while their inverse traces differ.
The construction uses a twisted cyclic unitary and an explicit positive Gram
factorization. No Riemann-hypothesis or arithmetic-realization assumption occurs.
-/

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

open scoped Matrix ComplexOrder

noncomputable section

namespace D5.S3.Midline.Cayley.TwistedCycleSampleRefutation

/-- The actual shifted matrix inverse. -/
def resolvent (A : Matrix (Fin 3) (Fin 3) ℂ) (t : ℝ) :
    Matrix (Fin 3) (Fin 3) ℂ := (A + (t : ℂ) • 1)⁻¹

/-- Proposed recovery from two distinct regular real samples, even with a
fixed principal compression and the first two ordinary trace moments. -/
def claim : Prop :=
  ∀ (A B : Matrix (Fin 3) (Fin 3) ℂ) (a b : ℝ),
    A.PosDef → B.PosDef → a ≠ b →
    Matrix.trace A = Matrix.trace B →
    Matrix.trace (A * A) = Matrix.trace (B * B) →
    A.submatrix Fin.succ Fin.succ = B.submatrix Fin.succ Fin.succ →
    Matrix.det (A + (a : ℂ) • 1) ≠ 0 →
    Matrix.det (B + (a : ℂ) • 1) ≠ 0 →
    Matrix.det (A + (b : ℂ) • 1) ≠ 0 →
    Matrix.det (B + (b : ℂ) • 1) ≠ 0 →
    Matrix.trace (resolvent A a) = Matrix.trace (resolvent B a) →
    Matrix.trace (resolvent A b) = Matrix.trace (resolvent B b) →
    Matrix.trace A⁻¹ = Matrix.trace B⁻¹

private def cycle (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, z; 1, 0, 0; 0, 1, 0]

private def gram (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![2, -1/2, -z/2; -1/2, 2, -1/2; -star z/2, -1/2, 2]

private def phaseOne : ℂ := 3/5 + (4/5) * Complex.I
private def phaseTwo : ℂ := 5/13 + (12/13) * Complex.I

private theorem phase_one_unit : star phaseOne * phaseOne = 1 := by
  apply Complex.ext <;> norm_num [phaseOne, Complex.mul_re, Complex.mul_im]

private theorem phase_two_unit : star phaseTwo * phaseTwo = 1 := by
  apply Complex.ext <;> norm_num [phaseTwo, Complex.mul_re, Complex.mul_im]

private theorem gram_positive (z : ℂ) (hz : star z * z = 1) : (gram z).PosDef := by
  have hf : gram z = (1 : Matrix (Fin 3) (Fin 3) ℂ) +
      (1/2 : ℝ) • ((1 - cycle z)ᴴ * (1 - cycle z)) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gram, cycle, Matrix.mul_apply, Fin.sum_univ_succ,
        Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.smul_apply,
        RCLike.real_smul_eq_coe_mul] <;>
      (try dsimp only [starRingEnd_apply] at *) <;> try ring
    linear_combination -(1/2 : ℂ) * hz
  rw [hf]
  exact Matrix.PosDef.one.add_posSemidef
    ((Matrix.posSemidef_conjTranspose_mul_self (1 - cycle z)).smul (by norm_num))

private theorem shifted_det (z : ℂ) (t : ℝ) (hz : star z * z = 1) :
    Matrix.det (gram z + (t : ℂ) • 1) =
      ((t : ℂ) + 2)^3 - 3/4 * ((t : ℂ) + 2) - (z + star z)/8 := by
  rw [Matrix.det_fin_three]
  simp [gram, Matrix.add_apply, Matrix.smul_apply]
  dsimp only [starRingEnd_apply] at *
  linear_combination -((t : ℂ) + 2)/4 * hz

private theorem trace_resolvent (z : ℂ) (t : ℝ) (hz : star z * z = 1) :
    Matrix.trace (resolvent (gram z) t) =
      (3 * ((t : ℂ) + 2)^2 - 3/4) /
        (((t : ℂ) + 2)^3 - 3/4 * ((t : ℂ) + 2) - (z + star z)/8) := by
  have ha : Matrix.trace (gram z + (t : ℂ) • 1).adjugate =
      3 * ((t : ℂ) + 2)^2 - 3/4 := by
    rw [Matrix.adjugate_fin_three]
    simp [Matrix.trace, Fin.sum_univ_succ, gram, Matrix.add_apply,
      Matrix.smul_apply]
    dsimp only [starRingEnd_apply] at *
    linear_combination -(1/4 : ℂ) * hz
  rw [resolvent, Matrix.inv_def, Ring.inverse_eq_inv, Matrix.trace_smul, ha,
    shifted_det z t hz]
  simp only [smul_eq_mul]
  ring

/-- The two real samples do not recover the inverse trace. -/
theorem result : ¬ claim := by
  intro h
  have hc : (gram phaseOne).submatrix Fin.succ Fin.succ =
      (gram phaseTwo).submatrix Fin.succ Fin.succ := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hm : Matrix.trace (gram phaseOne * gram phaseOne) =
      Matrix.trace (gram phaseTwo * gram phaseTwo) := by
    apply Complex.ext <;>
      norm_num [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ, gram,
        phaseOne, phaseTwo, Complex.mul_re, Complex.mul_im]
  have hregular (z : ℂ) (hz : star z * z = 1)
      (hr : z + star z = 6/5 ∨ z + star z = 10/13) :
      Matrix.det (gram z + ((-5/2 : ℝ) : ℂ) • 1) ≠ 0 ∧
      Matrix.det (gram z + ((-3/2 : ℝ) : ℂ) • 1) ≠ 0 := by
    rw [shifted_det z _ hz, shifted_det z _ hz]
    rcases hr with hr | hr <;> rw [hr] <;> norm_num
  have hr1 : phaseOne + star phaseOne = 6/5 := by
    apply Complex.ext <;> norm_num [phaseOne]
  have hr2 : phaseTwo + star phaseTwo = 10/13 := by
    apply Complex.ext <;> norm_num [phaseTwo]
  obtain ⟨h1a, h1b⟩ := hregular phaseOne phase_one_unit (Or.inl hr1)
  obtain ⟨h2a, h2b⟩ := hregular phaseTwo phase_two_unit (Or.inr hr2)
  have hs (t : ℝ) (ht : t = -5/2 ∨ t = -3/2) :
      Matrix.trace (resolvent (gram phaseOne) t) =
        Matrix.trace (resolvent (gram phaseTwo) t) := by
    rw [trace_resolvent _ _ phase_one_unit, trace_resolvent _ _ phase_two_unit]
    rcases ht with rfl | rfl <;> norm_num
  have hbad := h (gram phaseOne) (gram phaseTwo) (-5/2) (-3/2)
    (gram_positive _ phase_one_unit) (gram_positive _ phase_two_unit) (by norm_num)
    (by norm_num [Matrix.trace, Fin.sum_univ_succ, gram]) hm hc h1a h2a h1b h2b
    (hs _ (Or.inl rfl)) (hs _ (Or.inr rfl))
  have hbad' : Matrix.trace (resolvent (gram phaseOne) 0) =
      Matrix.trace (resolvent (gram phaseTwo) 0) := by simpa [resolvent] using hbad
  rw [trace_resolvent _ _ phase_one_unit, trace_resolvent _ _ phase_two_unit,
    hr1, hr2] at hbad'
  norm_num at hbad'

end D5.S3.Midline.Cayley.TwistedCycleSampleRefutation
