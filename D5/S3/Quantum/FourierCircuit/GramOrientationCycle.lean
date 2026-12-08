/- GID: D5/S3/Quantum/FourierCircuit/GramOrientationCycle
   generality: G
   mirror-B: D5/B/S3/Quantum/FourierCircuit/GramOrientationCycle
   mirror-E: none(waiver:matched-three-sector-gram-orientation-obstruction)
   anchors: []
   utility: none
   digest: Literal three-by-four sector Grams recover the signed cross-determinant cycle through adjugate traces, giving an exact root-free obstruction to simultaneous directional Bell constraints. -/
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Complex.Norm

open Matrix

namespace D5.S3.Quantum.FourierCircuit.GramOrientationCycle

variable {R : Type*} [CommRing R]
abbrev Sector (R : Type*) := Matrix (Fin 3) (Fin 4) R

def normal (U : Sector R) (i : Fin 4) : R :=
  (-1)^i.val * (U.submatrix id i.succAbove).det

def gram (U : Sector R) : Matrix (Fin 4) (Fin 4) R := Uᵀ*U

/-- The adjugate exactly recovers the oriented exterior-cube outer product of the 
3-row sector's oriented maximal-minor normal, even at deficient rank. -/
theorem gram_adjugate (U : Sector R) :
    (gram U).adjugate = vecMulVec (normal U) (normal U) := by
  ext i j
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  have h : (gram U).submatrix j.succAbove i.succAbove =
      (U.submatrix id j.succAbove)ᵀ * (U.submatrix id i.succAbove) := by
    ext a b
    rfl
  rw [h, Matrix.det_mul, Matrix.det_transpose]
  simp only [vecMulVec, normal, Matrix.of_apply, pow_add]
  ring

private theorem index_0_0 : (0 : Fin 4).succAbove (0 : Fin 3) = (1 : Fin 4) := by decide
private theorem index_0_1 : (0 : Fin 4).succAbove (1 : Fin 3) = (2 : Fin 4) := by decide
private theorem index_0_2 : (0 : Fin 4).succAbove (2 : Fin 3) = (3 : Fin 4) := by decide
private theorem index_1_0 : (1 : Fin 4).succAbove (0 : Fin 3) = (0 : Fin 4) := by decide
private theorem index_1_1 : (1 : Fin 4).succAbove (1 : Fin 3) = (2 : Fin 4) := by decide
private theorem index_1_2 : (1 : Fin 4).succAbove (2 : Fin 3) = (3 : Fin 4) := by decide
private theorem index_2_0 : (2 : Fin 4).succAbove (0 : Fin 3) = (0 : Fin 4) := by decide
private theorem index_2_1 : (2 : Fin 4).succAbove (1 : Fin 3) = (1 : Fin 4) := by decide
private theorem index_2_2 : (2 : Fin 4).succAbove (2 : Fin 3) = (3 : Fin 4) := by decide
private theorem index_3_0 : (3 : Fin 4).succAbove (0 : Fin 3) = (0 : Fin 4) := by decide
private theorem index_3_1 : (3 : Fin 4).succAbove (1 : Fin 3) = (1 : Fin 4) := by decide
private theorem index_3_2 : (3 : Fin 4).succAbove (2 : Fin 3) = (2 : Fin 4) := by decide

set_option maxHeartbeats 15000000 in
/-- The cross determinant is the *signed* pairing of the two actual normals. -/
theorem cross_det_dot (U V : Sector R) :
    (U*Vᵀ).det = normal U ⬝ᵥ normal V := by
  simp only [normal, dotProduct, Matrix.det_fin_three, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.submatrix_apply, Fin.sum_univ_four, id_eq,
    index_0_0, index_0_1, index_0_2, index_1_0, index_1_1, index_1_2,
    index_2_0, index_2_1, index_2_2, index_3_0, index_3_1, index_3_2]
  norm_num
  ring

private theorem outer_mul {n : Type*} [Fintype n] (u v w z : n → R) :
    vecMulVec u v * vecMulVec w z = (v ⬝ᵥ w) • vecMulVec u z := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec, Matrix.of_apply,
    dotProduct, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro k _
  ring

private theorem trace_outer {n : Type*} [Fintype n] (u v : n → R) :
    trace (vecMulVec u v) = u ⬝ᵥ v := by
  simp [Matrix.trace, vecMulVec, dotProduct]

/-- The determinant magnitude squared is readable from the two real marginal
Grams. No orientation choice enters this identity. -/
theorem cross_det_sq_from_grams (U V : Sector R) :
    ((U*Vᵀ).det)^2 = trace ((gram U).adjugate * (gram V).adjugate) := by
  rw [cross_det_dot, gram_adjugate, gram_adjugate, outer_mul, trace_smul, trace_outer]
  simp [smul_eq_mul, pow_two]

/-- The signed determinant product around a three-sector cycle is recovered
from three marginal Grams. Unlike the pairwise magnitudes, this retains an
orientation invariant that does not depend on the handedness of each sector. -/
theorem cross_cycle_from_grams (U V W : Sector R) :
    (U*Vᵀ).det * (V*Wᵀ).det * (W*Uᵀ).det =
      trace ((gram U).adjugate * (gram V).adjugate * (gram W).adjugate) := by
  simp only [cross_det_dot, gram_adjugate]
  rw [outer_mul, Matrix.smul_mul, outer_mul, trace_smul, trace_smul, trace_outer,
    dotProduct_comm (normal W) (normal U)]
  simp only [smul_eq_mul]
  ring


/-- The sign-blind squared magnitude and sign-sensitive cycle product are
sufficient to test the coupled directional restrictions without roots. -/
def directedGate (A B : Matrix (Fin 4) (Fin 4) ℝ) (d : ℝ) : Prop :=
  let S := A*B
  let T := trace S
  let W := trace (S*S)
  T+d ≤ 4 ∧ 16*d ≤ 16-8*T-T^2+2*W

/-- The (possibly available) positive orientation is blocked, computed solely
from the two original Grams, without taking a square root. -/
def positiveBlocked (A B : Matrix (Fin 4) (Fin 4) ℝ) : Prop :=
  let S := A*B
  let T := trace S
  let W := trace (S*S)
  let Z := trace (A.adjugate * B.adjugate)
  let J := 16-8*T-T^2+2*W
  (4-T < 0 ∨ (4-T)^2 < Z) ∨ (J < 0 ∨ J^2 < 256*Z)

private theorem bound_iff_sq_or_neg (x y : ℝ) (hy : 0 ≤ y) :
    x < y ↔ x < 0 ∨ x^2 < y^2 := by
  by_cases hx : x < 0
  · simp [hx, lt_of_lt_of_le hx hy]
  · simp only [hx, false_or]
    constructor
    · intro h
      nlinarith only [mul_pos (sub_pos.mpr h) (show 0 < y+x by linarith)]
    · intro h
      by_contra! hh
      nlinarith only [h, mul_nonneg (sub_nonneg.mpr hh) (show 0 ≤ x+y by linarith)]

theorem positive_blocked_iff (U V : Sector ℝ) :
    positiveBlocked (gram U) (gram V) ↔
      ¬ directedGate (gram U) (gram V) |(U*Vᵀ).det| := by
  dsimp only [positiveBlocked, directedGate]
  rw [← cross_det_sq_from_grams U V]
  have h1 := bound_iff_sq_or_neg (4 - trace (gram U * gram V)) (|(U * Vᵀ).det|)
    (abs_nonneg _)
  rw [sq_abs] at h1
  have h2 := bound_iff_sq_or_neg
    (16 - 8*trace (gram U * gram V) - (trace (gram U * gram V))^2 +
      2*trace ((gram U * gram V)*(gram U * gram V)))
    (16*|(U*Vᵀ).det|) (mul_nonneg (by norm_num) (abs_nonneg _))
  rw [mul_pow,sq_abs] at h2
  norm_num at h2
  rw [← h1, ← h2, not_and_or]
  constructor <;> intro h <;> rcases h with h|h <;> push Not at * <;>
    first | exact Or.inl (by linarith only [h]) | exact Or.inr (by linarith only [h])

private theorem forced_negative (U V : Sector ℝ)
    (hb : positiveBlocked (gram U) (gram V))
    (hg : directedGate (gram U) (gram V) (U*Vᵀ).det) : (U*Vᵀ).det < 0 := by
  by_contra! hn
  have h := (positive_blocked_iff U V).mp hb
  rw [abs_of_nonneg hn] at h
  exact h hg

/-- Three marginal Grams can directly rule out all actual oriented cross
tensors satisfying the directional Bell bounds. No handedness data are
assumed, nor is any change of sector basis required in the conclusion. -/
theorem gram_only_directional_cycle_excluded (U V W : Sector ℝ)
    (hab : positiveBlocked (gram U) (gram V))
    (hbc : positiveBlocked (gram V) (gram W))
    (hca : positiveBlocked (gram W) (gram U))
    (ht : 0 ≤ trace ((gram U).adjugate * (gram V).adjugate * (gram W).adjugate)) :
    ¬ (directedGate (gram U) (gram V) (U*Vᵀ).det ∧
       directedGate (gram V) (gram W) (V*Wᵀ).det ∧
       directedGate (gram W) (gram U) (W*Uᵀ).det) := by
  rintro ⟨p,q,r⟩
  rw [← cross_cycle_from_grams] at ht
  exact (not_lt_of_ge ht)
    (mul_neg_of_pos_of_neg (mul_pos_of_neg_of_neg (forced_negative U V hab p)
      (forced_negative V W hbc q)) (forced_negative W U hca r))

#print axioms gram_only_directional_cycle_excluded
#print axioms gram_adjugate
#print axioms cross_det_sq_from_grams
#print axioms cross_cycle_from_grams

end D5.S3.Quantum.FourierCircuit.GramOrientationCycle
