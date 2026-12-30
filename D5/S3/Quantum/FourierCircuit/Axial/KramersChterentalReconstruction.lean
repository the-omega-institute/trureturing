/- GID: D5/S3/Quantum/FourierCircuit/Axial/KramersChterentalReconstruction
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/Axial/KramersChterentalReconstruction
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Published quaternionic reconstruction determinant equals a selected physical profile mass gap squared. -/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

noncomputable section
set_option autoImplicit false
namespace D5.S3.Quantum.FourierCircuit.Axial.KramersChterentalReconstruction

/-- The published scalar in the order-three quaternionic reconstruction. -/
def reconstructionP (a b c d s t : ℝ) : ℝ :=
  (c^2+d^2)*s+(a*d-b*c)*t

/-- Four literal reduced real quaternion coordinate rows after the
published linear reconstruction row operations. -/
def reducedRows (a b c d s t : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![1+a,b,c,d;
      b*s+c*t,(1-a)*s+d*t,(1-a)*t-d*s,-b*t+c*s;
      b,1-a,d,-c;
      -(1+a)*s+d*t,-b*s-c*t,-b*t+c*s,(1+a)*t+d*s]

def actualRows (a b c d s t r : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  let M := reducedRows a b c d s t
  fun i j =>
    if i=0 then M 0 j
    else if i=1 then -M 0 j/2+M 1 j
    else if i=2 then -M 0 j/2-r*M 2 j
    else M 0 j/4-M 1 j/2+r*M 2 j/2-r*M 3 j

private theorem det4_expansion (M : Matrix (Fin 4) (Fin 4) ℝ) :
    M.det =
      M 0 0 * (M 1 1*M 2 2*M 3 3-M 1 1*M 2 3*M 3 2-M 1 2*M 2 1*M 3 3+
        M 1 2*M 2 3*M 3 1+M 1 3*M 2 1*M 3 2-M 1 3*M 2 2*M 3 1) -
      M 0 1 * (M 1 0*M 2 2*M 3 3-M 1 0*M 2 3*M 3 2-M 1 2*M 2 0*M 3 3+
        M 1 2*M 2 3*M 3 0+M 1 3*M 2 0*M 3 2-M 1 3*M 2 2*M 3 0) +
      M 0 2 * (M 1 0*M 2 1*M 3 3-M 1 0*M 2 3*M 3 1-M 1 1*M 2 0*M 3 3+
        M 1 1*M 2 3*M 3 0+M 1 3*M 2 0*M 3 1-M 1 3*M 2 1*M 3 0) -
      M 0 3 * (M 1 0*M 2 1*M 3 2-M 1 0*M 2 2*M 3 1-M 1 1*M 2 0*M 3 2+
        M 1 1*M 2 2*M 3 0+M 1 2*M 2 0*M 3 1-M 1 2*M 2 1*M 3 0) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ,Matrix.det_fin_three,Matrix.submatrix_apply]
  norm_num
  have h12 : (1 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have h21 : (2 : Fin 4).succAbove (1 : Fin 3) = 1 := by decide
  have h22 : (2 : Fin 4).succAbove (2 : Fin 3) = 3 := by decide
  have h31 : (3 : Fin 4).succAbove (1 : Fin 3) = 1 := by decide
  have h32 : (3 : Fin 4).succAbove (2 : Fin 3) = 2 := by decide
  simp only [h12,h21,h22,h31,h32]
  ring

/-- Exact residual determinant identity before imposing the unit norm. -/
theorem reduced_determinant_factor (a b c d s t : ℝ) :
    (reducedRows a b c d s t).det-4*(reconstructionP a b c d s t)^2 =
      -(a^2+b^2+c^2+d^2-1) *
        ((a^2+b^2+c^2+d^2)*t^2+4*(a*d-b*c)*s*t+4*(c^2+d^2)*s^2-t^2) := by
  rw [det4_expansion]
  simp [reducedRows,reconstructionP]
  ring

private theorem original_row_reduction (a b c d s t r : ℝ) :
    (actualRows a b c d s t r).det=r^2*(reducedRows a b c d s t).det := by
  rw [det4_expansion,det4_expansion]
  simp [actualRows,reducedRows]
  ring

/-- Published original coefficient determinant under its unit constraints. -/
theorem reconstruction_determinant (a b c d s t r : ℝ)
    (ha : a^2+b^2+c^2+d^2=1) (hr : r^2=3/4) :
    (actualRows a b c d s t r).det=3*(reconstructionP a b c d s t)^2 := by
  rw [original_row_reduction,hr]
  have h := reduced_determinant_factor a b c d s t
  rw [ha,sub_self,neg_zero,zero_mul] at h
  linarith

/-- The literal axial numerator change when conjugating s*i+t*j by a. -/
def axialNumeratorGap (a b c d s t : ℝ) : ℝ :=
  s*(a^2+b^2-c^2-d^2)+2*(b*c-a*d)*t-s

/-- The exact reconstruction determinant is the square of the actual axial
numerator gap, with the fixed 3/4 normalization. Its zero condition is
the selected physical repeated-profile row pair. -/
theorem determinant_axial_gap (a b c d s t r : ℝ)
    (ha : a^2+b^2+c^2+d^2=1) (hr : r^2=3/4) :
    (actualRows a b c d s t r).det=3/4*(axialNumeratorGap a b c d s t)^2 := by
  rw [reconstruction_determinant a b c d s t r ha hr]
  have h : axialNumeratorGap a b c d s t = -2*reconstructionP a b c d s t := by
    unfold axialNumeratorGap reconstructionP
    linear_combination s*ha
  rw [h]
  ring


def initialProfileMass (s r : ℝ) : ℝ := (1+s/r)/2

def rotatedProfileMass (a b c d s t r : ℝ) : ℝ :=
  (1+(s*(a^2+b^2-c^2-d^2)+2*(b*c-a*d)*t)/r)/2

/-- Exact determinant identity in normalized literal row masses;
the selected reconstruction system is singular precisely when the
two actual profile entries repeat. -/
theorem determinant_profile_mass_gap (a b c d s t r : ℝ)
    (ha : a^2+b^2+c^2+d^2=1) (hr : r^2=3/4) (hr0 : r ≠ 0) :
    (actualRows a b c d s t r).det =
      9/4*(rotatedProfileMass a b c d s t r-initialProfileMass s r)^2 := by
  rw [determinant_axial_gap a b c d s t r ha hr]
  have h : rotatedProfileMass a b c d s t r-initialProfileMass s r =
      axialNumeratorGap a b c d s t/(2*r) := by
    unfold rotatedProfileMass initialProfileMass axialNumeratorGap
    ring
  rw [h]
  field_simp
  linear_combination (12*(axialNumeratorGap a b c d s t)^2)*hr

theorem determinant_zero_iff_repeated_mass (a b c d s t r : ℝ)
    (ha : a^2+b^2+c^2+d^2=1) (hr : r^2=3/4) (hr0 : r ≠ 0) :
    (actualRows a b c d s t r).det=0 ↔
      rotatedProfileMass a b c d s t r=initialProfileMass s r := by
  rw [determinant_profile_mass_gap a b c d s t r ha hr hr0]
  constructor
  · intro h
    have hz : (rotatedProfileMass a b c d s t r-initialProfileMass s r)^2=0 := by linarith
    by_contra hn
    exact pow_ne_zero 2 (sub_ne_zero.mpr hn) hz
  · intro h
    rw [h,sub_self]
    norm_num

#print axioms determinant_profile_mass_gap
#print axioms determinant_zero_iff_repeated_mass

#print axioms reduced_determinant_factor
#print axioms reconstruction_determinant
#print axioms determinant_axial_gap

end D5.S3.Quantum.FourierCircuit.Axial.KramersChterentalReconstruction
