/- GID: D5/S3/Quantum/Schatten/NikiforovS6/Normalization
   generality: G
   mirror-B: D5/B/S3/Quantum/Schatten/NikiforovS6/Normalization
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Sign switching puts a row of ones inside a principal core. -/

import D5.S3.Quantum.Schatten.NikiforovS6.PrincipalCore
import D5.S3.Quantum.Schatten.NikiforovS6.SpectralReduction

/-! Simultaneous row and column switching and selection of the normalized core. -/

namespace D5.S3.Quantum.Schatten.NikiforovS6

open Matrix

private theorem sign_mul_sign {x y : ℝ} (hx : x = 1 ∨ x = -1) (hy : y = 1 ∨ y = -1) :
    x * y = 1 ∨ x * y = -1 := by
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> norm_num

/-- A diagonal sign similarity preserves the singular values and trace of a
symmetric sign matrix and turns the chosen positive row into ones. -/
theorem normalize_at_positive_diagonal {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hSign : IsSignMatrix A) (j : Fin n) (hj : A j j = 1) :
    ∃ X : Matrix (Fin n) (Fin n) ℝ, X.IsSymm ∧ IsSignMatrix X ∧
      X.rank = A.rank ∧ X.trace = A.trace ∧ (∀ i, X j i = 1) ∧
      ∀ i, gramSingularValue X i = gramSingularValue A i := by
  let D := diagonal (A j)
  let X := D * A * D
  have hentry (i k : Fin n) : X i k = A j i * A i k * A j k := by
    simp [X, D, diagonal_mul, mul_diagonal]
  have hsquare (i : Fin n) : A j i * A j i = 1 := by
    rcases hSign j i with hi | hi <;> norm_num [hi]
  have hD : D * D = 1 := by
    rw [show D * D = diagonal (fun i => A j i * A j i) from diagonal_mul_diagonal _ _]
    simp [hsquare]
  have hunit : IsUnit D.det := isUnit_iff_ne_zero.mpr (det_ne_zero_of_left_inverse hD)
  have hX : X.IsSymm := by
    ext i k
    simp only [transpose_apply, hentry, hA.apply i k]
    ring
  refine ⟨X, hX, fun i k => by
    rw [hentry]
    exact sign_mul_sign (sign_mul_sign (hSign j i) (hSign i k)) (hSign j k), ?_, ?_, ?_, ?_⟩
  · change (D * A * D).rank = A.rank
    rw [rank_mul_eq_left_of_isUnit_det _ _ hunit, rank_mul_eq_right_of_isUnit_det _ _ hunit]
  · unfold Matrix.trace
    apply Finset.sum_congr rfl
    intro i _
    change X i i = A i i
    rw [hentry, mul_right_comm, hsquare, one_mul]
  · intro i
    rw [hentry, hj, one_mul, hsquare]
  · have hcA : Aᴴ = A := by simpa only [conjTranspose_eq_transpose_of_trivial] using hA.eq
    have hcX : Xᴴ = X := by simpa only [conjTranspose_eq_transpose_of_trivial] using hX.eq
    have hXX : X * X = D * (A * A) * D := by
      simp only [X, Matrix.mul_assoc]
      conv_lhs =>
        rhs
        rhs
        rw [← Matrix.mul_assoc D, hD, Matrix.one_mul]
    have hpoly : (Xᴴ * X).charpoly = (Aᴴ * A).charpoly := by
      rw [hcX, hcA, hXX, charpoly_mul_comm (D * (A * A)), ← Matrix.mul_assoc, hD, Matrix.one_mul]
    let hGX := (Matrix.posSemidef_conjTranspose_mul_self X).isHermitian
    let hGA := (Matrix.posSemidef_conjTranspose_mul_self A).isHermitian
    have he := (hGX.eigenvalues_eq_eigenvalues_iff hGA).mpr hpoly
    intro i
    exact congrArg Real.sqrt (congrFun he i)

/-- A nonempty sign matrix of trace zero has a positive diagonal entry. -/
theorem positive_diagonal_of_trace_zero {n : ℕ} (hn : 0 < n)
    {A : Matrix (Fin n) (Fin n) ℝ} (hSign : IsSignMatrix A) (htrace : A.trace = 0) :
    ∃ j, A j j = 1 := by
  by_contra h
  push Not at h
  have hdiag j : A j j = -1 := (hSign j j).resolve_left (h j)
  have ht : (n : ℝ) = 0 := by
    simpa [Matrix.trace, hdiag, nsmul_eq_mul] using htrace
  exact hn.ne' (by exact_mod_cast ht)

/-- Relabeling the core indices preserves the full Schur reconstruction. -/
theorem relabel_schur {n k : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (e : Fin k → Fin n) (p : Equiv.Perm (Fin k))
    (h : A = A.submatrix id e * (A.submatrix e e)⁻¹ * (A.submatrix id e)ᵀ) :
    A = A.submatrix id (e ∘ p) * (A.submatrix (e ∘ p) (e ∘ p))⁻¹ *
      (A.submatrix id (e ∘ p))ᵀ := by
  let B := A.submatrix e e
  let U := A.submatrix id e
  change A = U.submatrix id p * (B.submatrix p p)⁻¹ * (U.submatrix id p)ᵀ
  rw [inv_submatrix_equiv, transpose_submatrix, submatrix_mul_equiv U B⁻¹ id p p,
    submatrix_mul_equiv (U * B⁻¹) Uᵀ id p id, submatrix_id_id]
  exact h

/-- Choose an invertible order-six principal core whose first column is the
normalized column. The Schur identity uses the same selected columns. -/
theorem normalized_principal_core {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsSymm) (hr : A.rank = 6) {j : Fin n} (hj : ∀ i, A j i = 1) :
    ∃ e : Fin 6 ↪ Fin n, e 0 = j ∧ (A.submatrix e e).det ≠ 0 ∧
      A = A.submatrix id e * (A.submatrix e e)⁻¹ * (A.submatrix id e)ᵀ := by
  classical
  have hn : A.col j ≠ 0 := by
    intro h
    have he := congrFun h j
    simp [Matrix.col, hj] at he
  have hh := exists_principal_core_containing hA j hn
  rw [hr] at hh
  obtain ⟨e, ⟨p, hp⟩, hd, hSchur⟩ := hh
  let π : Fin 6 ≃ Fin 6 := Equiv.swap 0 p
  let e' := π.toEmbedding.trans e
  have h0 : e' 0 = j := by simp [e', π, hp]
  let B := A.submatrix e e
  have hB : A.submatrix e' e' = B.submatrix π π := rfl
  refine ⟨e', h0, ?_, relabel_schur e π hSchur⟩
  rwa [hB, det_submatrix_equiv_self]

end D5.S3.Quantum.Schatten.NikiforovS6
