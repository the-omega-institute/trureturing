/- GID: D5/S3/SpectralTopology/RealSymmetricEigenvaluePerturbation
   generality: G
   mirror-B: D5/B/S3/SpectralTopology/RealSymmetricEigenvaluePerturbation
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Entrywise perturbation bounds for the sorted eigenvalues of finite real symmetric matrices. -/

import D5.S3.SpectralTopology.HermitianEigenvaluePerturbation

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Matrix

namespace D5.S3.SpectralTopology.RealSymmetricEigenvaluePerturbation

open D5.S3.SpectralTopology.HermitianEigenvaluePerturbation
  (abs_eigenvalues0_sub_le_of_entry_le)

private def complexReindex {ι : Type*} {n : ℕ} (e : ι ≃ Fin n)
    (A : Matrix ι ι ℝ) : Matrix (Fin n) (Fin n) ℂ :=
  ((reindex e e) A).map Complex.ofRealHom

private theorem complexReindex_hermitian {ι : Type*} {n : ℕ} (e : ι ≃ Fin n)
    {A : Matrix ι ι ℝ} (hA : A.IsHermitian) : (complexReindex e A).IsHermitian := by
  apply Matrix.IsHermitian.ext
  intro i j
  change star ((A (e.symm j) (e.symm i) : ℝ) : ℂ) = ((A (e.symm i) (e.symm j) : ℝ) : ℂ)
  rw [Complex.star_def, Complex.conj_ofReal, hA.isSymm.apply]

private theorem complexReindex_eigenvalues₀ {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (e : ι ≃ Fin n) {A : Matrix ι ι ℝ} (hA : A.IsHermitian)
    (k : Fin (Fintype.card ι)) :
    (complexReindex_hermitian e hA).eigenvalues₀ (Fin.cast (Fintype.card_congr e) k) =
      hA.eigenvalues₀ k := by
  have hroots : ((complexReindex e A).charpoly.roots.map Complex.re) = A.charpoly.roots := by
    unfold complexReindex
    rw [Matrix.charpoly_map, Matrix.charpoly_reindex, hA.splits_charpoly.roots_map]
    simp [Multiset.map_map]
  have hlist : List.ofFn (complexReindex_hermitian e hA).eigenvalues₀ =
      List.ofFn hA.eigenvalues₀ := by
    rw [← (complexReindex_hermitian e hA).sort_roots_charpoly_eq_eigenvalues₀,
      ← hA.sort_roots_charpoly_eq_eigenvalues₀]
    change ((complexReindex e A).charpoly.roots.map Complex.re).sort (· ≥ ·) =
      (A.charpoly.roots.map id).sort (· ≥ ·)
    rw [hroots, Multiset.map_id]
  have hk : k.val < Fintype.card (Fin n) := (Fin.cast (Fintype.card_congr e) k).isLt
  have h := congrArg (fun l : List ℝ => l[k.val]?) hlist
  simp only [List.getElem?_ofFn, dite_eq_left hk, dite_eq_left k.isLt, Option.some.injEq] at h
  have hcast : (⟨k.val, hk⟩ : Fin (Fintype.card (Fin n))) = Fin.cast (Fintype.card_congr e) k :=
    Fin.ext rfl
  have heta : (⟨k.val, k.isLt⟩ : Fin (Fintype.card ι)) = k := Fin.ext rfl
  rw [hcast, heta] at h
  exact h

/-- The existing entrywise Weyl bound applied to real symmetric matrices through a finite
reindexing and complexification. -/
theorem abs_eigenvalues₀_sub_le_of_real_entry_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    {n : ℕ} (e : ι ≃ Fin n) {A Ahat : Matrix ι ι ℝ}
    (hA : A.IsHermitian) (hAhat : Ahat.IsHermitian) {ε : ℝ}
    (hentry : ∀ i j, |Ahat i j - A i j| ≤ ε) (k : Fin (Fintype.card ι)) :
    |hAhat.eigenvalues₀ k - hA.eigenvalues₀ k| ≤ (n : ℝ) * ε := by
  have h := abs_eigenvalues0_sub_le_of_entry_le (complexReindex_hermitian e hA)
    (complexReindex_hermitian e hAhat) (ε := ε) (k := Fin.cast (Fintype.card_congr e) k)
    (fun i j => by
      change ‖((Ahat (e.symm i) (e.symm j) : ℝ) : ℂ) -
        ((A (e.symm i) (e.symm j) : ℝ) : ℂ)‖ ≤ ε
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
      exact hentry _ _)
  rwa [complexReindex_eigenvalues₀, complexReindex_eigenvalues₀] at h


end D5.S3.SpectralTopology.RealSymmetricEigenvaluePerturbation
