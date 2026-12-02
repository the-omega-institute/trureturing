/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/SignedFlips/HuangDirectionalResponse
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/SignedFlips/HuangDirectionalResponse
   mirror-E: none(waiver:registration-audit-pending)
   anchors: [mathlib/module/Archive.Sensitivity]
   utility: none
   digest: Exterior defects of directional responses realize the Huang Gram deficit. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCriticalSpectrum

/-! Omega original. The Gram matrix of the defects of the compressed directional
responses is the difference between the ambient Clifford and compressed
Laplacian Gram matrices. -/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.SignedFlips.HuangDirectionalResponse

open BalancedCriticalSpectrum (Q gamma anticommutator)
open private coeff matrix_coeff from
  D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCriticalSpectrum
open private huangMatrix huangMatrix_symmetric from
  D5.S3.Combinatorics.Graph.HypercubeSubQuorum

local notation "⟪" u ", " v "⟫" => dotProduct u v

/-- The shifted ambient Huang operator on the critical cube. -/
def shifted (d : ℕ) (v : Q (d * d) → ℝ) : Q (d * d) → ℝ :=
  (d : ℝ) • v - (huangMatrix (d * d)).mulVec v

private theorem shifted_symmetric {d : ℕ} (u v : Q (d * d) → ℝ) :
    ⟪shifted d u, v⟫ = ⟪u, shifted d v⟫ := by
  have hsym : (huangMatrix (d * d)).IsSymm :=
    Matrix.IsSymm.ext (fun x y => huangMatrix_symmetric y x)
  rw [shifted, shifted, sub_dotProduct, dotProduct_sub, smul_dotProduct, dotProduct_smul]
  have hmove := hsym.dotProduct_mulVec_comm (x := u) (y := v)
  rw [dotProduct_comm ((huangMatrix (d * d)).mulVec u) v]
  rw [← hmove]

private theorem shifted_square {d : ℕ} (v : Q (d * d) → ℝ) :
    shifted d (shifted d v) = (2 * (d : ℝ)) • shifted d v := by
  have hsquare : (huangMatrix (d * d)).mulVec ((huangMatrix (d * d)).mulVec v) =
      ((d : ℝ) ^ 2) • v := by
    rw [matrix_coeff, matrix_coeff, (coeff (d * d)).symm_apply_apply,
      Sensitivity.f_squared, map_smul]
    norm_num [pow_two]
  simp only [shifted, Matrix.mulVec_sub, Matrix.mulVec_smul, hsquare]
  ext x
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Twice the tangent driving term scaled by the critical degree is an eigenvector
of the shifted operator. -/
private theorem shifted_directional {d : ℕ} {f : Q (d * d) → ℝ}
    (hf : (huangMatrix (d * d)).mulVec f = (d : ℝ) • f) (i : Fin (d * d)) :
    shifted d ((d : ℝ) • gamma i f - f) =
      (2 * (d : ℝ)) • ((d : ℝ) • gamma i f - f) := by
  have ha := anticommutator i f
  rw [hf, map_smul, ← eq_sub_iff_add_eq] at ha
  simp only [shifted, Matrix.mulVec_sub, Matrix.mulVec_smul, ha, hf]
  ext x
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Suppose two signed responses are supported on a common set. When each shifted
response agrees with its Clifford driving term on that set, the inner product of
their exterior defects is the ambient driving Gram entry minus twice the
critical degree times the compressed response entry. -/
theorem exterior_response_gram {d : ℕ} {C : Finset (Q (d * d))}
    {f u v : Q (d * d) → ℝ}
    (hf : (huangMatrix (d * d)).mulVec f = (d : ℝ) • f)
    {i j : Fin (d * d)}
    (hu : ∀ x ∉ C, u x = 0) (hv : ∀ x ∉ C, v x = 0)
    (hi : ∀ x ∈ C, shifted d u x = ((d : ℝ) • gamma i f - f) x)
    (hj : ∀ x ∈ C, shifted d v x = ((d : ℝ) • gamma j f - f) x) :
    let a := (d : ℝ) • gamma i f - f
    let b := (d : ℝ) • gamma j f - f
    ⟪shifted d u - a, shifted d v - b⟫ =
      ⟪a, b⟫ - (2 * (d : ℝ)) * ⟪u, b⟫ := by
  classical
  dsimp only
  let a := (d : ℝ) • gamma i f - f
  let b := (d : ℝ) • gamma j f - f
  have hub : ⟪u, shifted d v⟫ = ⟪u, b⟫ := by
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ C
    · rw [hj x hx]
    · rw [hu x hx, zero_mul, zero_mul]
  have hva : ⟪v, shifted d u⟫ = ⟪v, a⟫ := by
    unfold dotProduct
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : x ∈ C
    · rw [hi x hx]
    · rw [hv x hx, zero_mul, zero_mul]
  have huv : ⟪v, a⟫ = ⟪u, b⟫ := by
    rw [← hva, ← hub, ← shifted_symmetric, dotProduct_comm]
  have hfirst : ⟪shifted d u, shifted d v⟫ = (2 * (d : ℝ)) * ⟪u, b⟫ := by
    rw [shifted_symmetric, shifted_square, dotProduct_smul, hub]
    rfl
  have hsecond : ⟪shifted d u, b⟫ = (2 * (d : ℝ)) * ⟪u, b⟫ := by
    rw [shifted_symmetric, show shifted d b = _ from shifted_directional hf j,
      dotProduct_smul]
    rfl
  have hthird : ⟪a, shifted d v⟫ = (2 * (d : ℝ)) * ⟪u, b⟫ := by
    rw [dotProduct_comm a, shifted_symmetric,
      show shifted d a = _ from shifted_directional hf i, dotProduct_smul, huv]
    rfl
  change ⟪shifted d u - a, shifted d v - b⟫ =
    ⟪a, b⟫ - (2 * (d : ℝ)) * ⟪u, b⟫
  rw [sub_dotProduct, dotProduct_sub (shifted d u) (shifted d v) b,
    dotProduct_sub a (shifted d v) b, hfirst, hsecond, hthird]
  ring

#print axioms exterior_response_gram

end D5.S3.Combinatorics.Graph.HypercubeCritical.SignedFlips.HuangDirectionalResponse
