/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Q9HalfComponentExtraction
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Q9HalfComponentExtraction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Archive.Sensitivity]
   utility: none
   digest: Transverse orthogonality separates a ternary Huang lift from the full support. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCriticalSpectrum

/-! In the first-coordinate decomposition, the opposite half of a Huang
eigenvector is determined by its first half. If a piece of the first half
has an independent ternary extension and has zero signed pairing with the
rest, its opposite half agrees with the full word on its support. -/

set_option autoImplicit false

noncomputable section

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9HalfComponentExtraction

open scoped BigOperators Matrix
open BalancedCriticalSpectrum (Q)
open D5.S3.Combinatorics.Graph.Hypercube (hypercube)
open private huangMatrix huangMatrix_symmetric from
  D5.S3.Combinatorics.Graph.HypercubeSubQuorum
open private coeff coeff_apply matrix_coeff matrix_support from
  D5.S3.Combinatorics.Graph.HypercubeCritical.BalancedCriticalSpectrum

/-- The opposite half computed from the first half in Huang's block convention. -/
def opposite (first : Q 8 → ℝ) : Q 8 → ℝ :=
  (3 : ℝ) • first - (huangMatrix 8).mulVec first

private theorem transverse_pair (a b : Q 8 → ℝ) :
    (huangMatrix 8).mulVec a ⬝ᵥ b = a ⬝ᵥ (huangMatrix 8).mulVec b := by
  have hsymm : (huangMatrix 8).transpose = huangMatrix 8 := by
    ext x y
    exact huangMatrix_symmetric y x
  rw [dotProduct_comm, ← Matrix.dotProduct_transpose_mulVec, hsymm]

private theorem transverse_square (b : Q 8 → ℝ) :
    (huangMatrix 8).mulVec ((huangMatrix 8).mulVec b) = (8 : ℝ) • b := by
  rw [matrix_coeff, matrix_coeff, (coeff 8).symm_apply_apply, Sensitivity.f_squared,
    map_smul]
  norm_num

/-- The Gram form on the two halves of a lifted pair. -/
private theorem lift_dotProduct (a b : Q 8 → ℝ) :
    a ⬝ᵥ b + opposite a ⬝ᵥ opposite b =
      18 * (a ⬝ᵥ b) - 6 * (a ⬝ᵥ (huangMatrix 8).mulVec b) := by
  simp only [opposite, sub_dotProduct, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, transverse_pair, transverse_square, smul_eq_mul]
  ring

/-- Subtraction of the first halves commutes with extension to the other half. -/
private theorem opposite_sub (a b : Q 8 → ℝ) : opposite (a - b) = opposite a - opposite b := by
  rw [opposite, Matrix.mulVec_sub, smul_sub]
  simp only [opposite]
  abel

/-- A ternary extension of a separated piece agrees with the whole word
wherever that extension is nonzero. -/
private theorem opposite_eq_on_support {piece whole : Q 8 → ℝ}
    (hdisjoint : piece ⬝ᵥ (whole - piece) = 0)
    (hseparated : piece ⬝ᵥ (huangMatrix 8).mulVec (whole - piece) = 0)
    (hpiece : ∀ x, opposite piece x = -1 ∨ opposite piece x = 0 ∨ opposite piece x = 1)
    (hwhole : ∀ x, |opposite whole x| ≤ 1)
    (x : Q 8) (hx : opposite piece x ≠ 0) : opposite whole x = opposite piece x := by
  have horth := lift_dotProduct piece (whole - piece)
  rw [hdisjoint, hseparated, opposite_sub] at horth
  have hzero : opposite piece ⬝ᵥ (opposite whole - opposite piece) = 0 := by
    linarith
  have hsum : ∑ y, opposite piece y * (opposite piece y - opposite whole y) = 0 := by
    change opposite piece ⬝ᵥ (opposite piece - opposite whole) = 0
    rw [dotProduct_sub] at hzero ⊢
    linarith
  have hnonneg (y : Q 8) (_ : y ∈ Finset.univ) :
      0 ≤ opposite piece y * (opposite piece y - opposite whole y) := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hwhole y)
    rcases hpiece y with h | h | h <;> rw [h] <;> linarith
  have hpoint := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum x (Finset.mem_univ x)
  exact (sub_eq_zero.mp ((mul_eq_zero.mp hpoint).resolve_left hx)).symm

/-- A piece selected from the first half can be extracted if no cube edge
joins it to the rest of that half. -/
private theorem opposite_eq_on_support_of_no_edge {piece rest : Q 8 → ℝ}
    (hdisjoint : ∀ y, piece y ≠ 0 → rest y = 0)
    (hnoedge : ∀ y z, piece y ≠ 0 → rest z ≠ 0 → ¬ (hypercube 8).Adj y z)
    (hpiece : ∀ y, opposite piece y = -1 ∨ opposite piece y = 0 ∨ opposite piece y = 1)
    (hwhole : ∀ y, |opposite (piece + rest) y| ≤ 1)
    (x : Q 8) (hx : opposite piece x ≠ 0) : opposite (piece + rest) x = opposite piece x := by
  classical
  have hcancel : piece + rest - piece = rest := by abel
  apply opposite_eq_on_support (piece := piece) (whole := piece + rest) _ _ hpiece hwhole x hx
  · rw [hcancel]
    apply Finset.sum_eq_zero
    intro y _
    by_cases h : piece y = 0
    · simp [h]
    · simp [hdisjoint y h]
  · rw [hcancel]
    apply Finset.sum_eq_zero
    intro y _
    by_cases h : piece y = 0
    · simp [h]
    · have hrow : (huangMatrix 8).mulVec rest y = 0 := by
        change ∑ z, huangMatrix 8 y z * rest z = 0
        apply Finset.sum_eq_zero
        intro z _
        by_cases hz : rest z = 0
        · simp [hz]
        · have hz' := matrix_support y z
          rw [if_neg (hnoedge y z h hz), abs_eq_zero] at hz'
          simp [hz']
      simp [hrow]

/-- The opposite-half formula is the first block row of the Huang eigenvalue equation. -/
private theorem opposite_of_eigenvector {v : Sensitivity.V 9}
    (hv : Sensitivity.f 9 v = (3 : ℝ) • v) :
    opposite (fun x => Sensitivity.ε x v.1) = fun x => Sensitivity.ε x v.2 := by
  have hrow : Sensitivity.f 8 v.1 + v.2 = (3 : ℝ) • v.1 := by
    rw [Sensitivity.f_succ_apply] at hv
    exact congrArg Prod.fst hv
  simp only [← coeff_apply 8]
  rw [opposite, matrix_coeff, (coeff 8).symm_apply_apply, ← map_smul, ← map_sub]
  have hvec : (3 : ℝ) • v.1 - Sensitivity.f 8 v.1 = v.2 :=
    sub_eq_iff_eq_add.mpr (by simpa only [add_comm] using hrow.symm)
  rw [hvec]

/-- The opposite half of a nine-cube eigenword agrees with the independent
ternary lift of a separated piece wherever that lift is nonzero. -/
theorem second_half_agrees_on_piece {v : Sensitivity.V 9}
    (hv : Sensitivity.f 9 v = (3 : ℝ) • v) {piece rest : Q 8 → ℝ}
    (hfirst : ∀ x, Sensitivity.ε x v.1 = (piece + rest) x)
    (hdisjoint : ∀ x, piece x ≠ 0 → rest x = 0)
    (hnoedge : ∀ x y, piece x ≠ 0 → rest y ≠ 0 → ¬ (hypercube 8).Adj x y)
    (hpiece : ∀ x, opposite piece x = -1 ∨ opposite piece x = 0 ∨ opposite piece x = 1)
    (hsecond : ∀ x, |Sensitivity.ε x v.2| ≤ 1)
    (x : Q 8) (hx : opposite piece x ≠ 0) : Sensitivity.ε x v.2 = opposite piece x := by
  have hw : opposite (piece + rest) = fun y => Sensitivity.ε y v.2 := by
    rw [← funext hfirst, opposite_of_eigenvector hv]
  have hbounded (y : Q 8) : |opposite (piece + rest) y| ≤ 1 := by
    rw [congrFun hw y]
    exact hsecond y
  rw [← congrFun hw x]
  exact opposite_eq_on_support_of_no_edge hdisjoint hnoedge hpiece hbounded x hx

#print axioms second_half_agrees_on_piece

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Q9HalfComponentExtraction
