/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Hermitian
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Hermitian
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Unitary diagonalization of the Cayley adjacency for q congruent to one modulo four. -/

import D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.ProjectiveAction
import D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.SourceMatrices
import Mathlib.Analysis.Matrix.Spectrum

/-! Unitary diagonalization of the Cayley adjacency for q congruent to one modulo four. -/

set_option autoImplicit false

open scoped Matrix MatrixGroups
open D5.S3.Combinatorics.Graph.CayleyGraphs.RazafimahatratraQuestion42

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan

variable (F : Type*) [Field F]

private theorem upperSL_matrix (t : F) :
    (upperSL F t : Matrix (Fin 2) (Fin 2) F) = !![1, t; 0, 1] := by
  rw [upperSL, Matrix.SpecialLinearGroup.transvection_coe]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.single]

private theorem upper_isConj_inv_of_isSquare (hsq : IsSquare (-1 : F)) :
    IsConj (upper F 1) (upper F 1)⁻¹ := by
  obtain ⟨r, hr⟩ := hsq
  have hr0 : r ≠ 0 := by
    rintro rfl
    simp at hr
  have hrinv : r = -r⁻¹ := by
    apply mul_left_cancel₀ hr0
    rw [← hr, mul_neg, mul_inv_cancel₀ hr0]
  let d := D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Projective.squareScalingSL r hr0
  have hmul : d * upperSL F 1 = upperSL F (-1) * d := by
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul, upperSL_matrix]
    change (!![r, 0; 0, r⁻¹] : Matrix (Fin 2) (Fin 2) F) * !![1, 1; 0, 1] =
      !![1, -1; 0, 1] * !![r, 0; 0, r⁻¹]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
    exact hrinv
  have hinv : (upperSL F (1 : F))⁻¹ = upperSL F (-1) :=
    Matrix.SpecialLinearGroup.transvection_inv _ _
  let π := QuotientGroup.mk' (Subgroup.center (SL(2, F)))
  refine isConj_iff.mpr ⟨π d, mul_inv_eq_iff_eq_mul.mpr ?_⟩
  change π d * π (upperSL F 1) = (π (upperSL F 1))⁻¹ * π d
  rw [← map_inv, hinv, ← map_mul, ← map_mul, hmul]

variable [Finite F]

private theorem upper_isConj_inv (hq : Nat.card F % 4 = 1) :
    IsConj (upper F 1) (upper F 1)⁻¹ := by
  let := Fintype.ofFinite F
  apply upper_isConj_inv_of_isSquare F
  apply FiniteField.isSquare_neg_one_iff.mpr
  rw [← Nat.card_eq_fintype_card, hq]
  decide

private theorem generators_inv_iff (hq : Nat.card F % 4 = 1)
    (c : PSL(2, F) × PSL(2, F)) : c⁻¹ ∈ generators F ↔ c ∈ generators F :=
  D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan.Connection.connection_inv_iff (upper_isConj_inv F hq) c

theorem adjacency_isHermitian (hq : Nat.card F % 4 = 1) :
    (adjacencyMatrix (generators F)).IsHermitian := by
  classical
  apply Matrix.IsHermitian.ext
  intro u v
  have hArc : arc (generators F) v u ↔ arc (generators F) u v := by
    unfold arc
    simpa only [mul_inv_rev, inv_inv] using generators_inv_iff F hq (v * u⁻¹)
  simp only [adjacencyMatrix, hArc, apply_ite star, star_one, star_zero]

/-- The literal adjacency matrix is unitarily diagonalizable with real eigenvalues. -/
theorem adjacency_diagonalizable (hq : Nat.card F % 4 = 1) :
    letI := Fintype.ofFinite (PSL(2, F) × PSL(2, F))
    letI := Classical.decEq (PSL(2, F) × PSL(2, F))
    ∃ (U : Matrix.unitaryGroup (PSL(2, F) × PSL(2, F)) ℂ)
      (d : PSL(2, F) × PSL(2, F) → ℝ),
      adjacencyMatrix (generators F) =
        (U : Matrix _ _ ℂ) * Matrix.diagonal (fun i => (d i : ℂ)) * star (U : Matrix _ _ ℂ) := by
  let := Fintype.ofFinite (PSL(2, F) × PSL(2, F))
  let := Classical.decEq (PSL(2, F) × PSL(2, F))
  let hA := adjacency_isHermitian F hq
  exact ⟨hA.eigenvectorUnitary, hA.eigenvalues, hA.spectral_theorem⟩

end D5.S3.Combinatorics.Graph.CayleyGraphs.PSL2Jordan
