/- GID: D5/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/RankOneInterlacing
   generality: G
   mirror-B: D5/B/S3/Combinatorics/SpectralGraph/JadavCliqueBounds/Spectral/RankOneInterlacing
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional]
   utility: none
   digest: Rank-one interlacing of ordered Hermitian eigenvalues. -/

import D5.S3.SpectralTopology.HermitianEigenvaluePerturbation
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-! Rank-one interlacing of ordered Hermitian eigenvalues. -/

open Module (finrank)
open scoped InnerProductSpace
namespace Jadav42427
open D5.S3.SpectralTopology.HermitianEigenvaluePerturbation
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable [FiniteDimensional ℂ E] {n : ℕ} {T S : E →ₗ[ℂ] E}

theorem eigenvalues_le_of_rayleigh_le (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hn : finrank ℂ E = n) (i : Fin n)
    (h : ∀ x : E, ‖x‖ = 1 → RCLike.re ⟪T x, x⟫_ℂ ≤ RCLike.re ⟪S x, x⟫_ℂ) :
    hT.eigenvalues hn i ≤ hS.eigenvalues hn i := by
  obtain ⟨V, hV, hTlow⟩ := exists_submodule_forall_unit_eigenvalue_le_re_inner hT hn i
  obtain ⟨x, hx, hxnorm, hSup⟩ := exists_unit_vector_re_inner_le_eigenvalue hS hn i V hV
  exact (hTlow x hx hxnorm).trans ((h x hxnorm).trans hSup)

theorem eigenvalues_interlace_on_hyperplane (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hn : finrank ℂ E = n) (i j : Fin n) (hij : j.val = i.val + 1)
    (K : Submodule ℂ E) (hK : finrank ℂ E ≤ finrank ℂ K + 1)
    (hag : ∀ x ∈ K, RCLike.re ⟪S x, x⟫_ℂ ≤ RCLike.re ⟪T x, x⟫_ℂ) :
    hS.eigenvalues hn j ≤ hT.eigenvalues hn i := by
  obtain ⟨V, hV, hSlow⟩ := exists_submodule_forall_unit_eigenvalue_le_re_inner hS hn j
  have hdim : (i : ℕ) + 1 ≤ finrank ℂ (V ⊓ K : Submodule ℂ E) := by
    have h := Submodule.finrank_sup_add_finrank_inf_eq V K
    have h' := Submodule.finrank_le (V ⊔ K)
    omega
  have hcap := Submodule.finrank_le (V ⊓ K : Submodule ℂ E)
  let k : Fin n := ⟨finrank ℂ (V ⊓ K : Submodule ℂ E) - 1, by omega⟩
  have hk : finrank ℂ (V ⊓ K : Submodule ℂ E) = (k : ℕ) + 1 := by
    change _ = _ - 1 + 1
    omega
  obtain ⟨x, hx, hxnorm, hTup⟩ :=
    exists_unit_vector_re_inner_le_eigenvalue hT hn k (V ⊓ K) hk
  have hik : i ≤ k := by
    change i.val ≤ finrank ℂ (V ⊓ K : Submodule ℂ E) - 1
    omega
  exact (hSlow x hx.1 hxnorm).trans
    ((hag x hx.2).trans (hTup.trans (hT.eigenvalues_antitone hn hik)))

theorem rankOne_interlacing (hT : T.IsSymmetric) (hS : S.IsSymmetric)
    (hn : finrank ℂ E = n) (v : E) (a : ℝ) (ha : 0 ≤ a)
    (hupdate : ∀ x : E, S x = T x + (a : ℂ) • (⟪v, x⟫_ℂ • v)) :
    (∀ i, hT.eigenvalues hn i ≤ hS.eigenvalues hn i) ∧
    (∀ i j : Fin n, j.val = i.val + 1 → hS.eigenvalues hn j ≤ hT.eigenvalues hn i) := by
  constructor
  · intro i
    apply eigenvalues_le_of_rayleigh_le hT hS hn i
    intro x _
    have hq : RCLike.re ⟪S x, x⟫_ℂ =
        RCLike.re ⟪T x, x⟫_ℂ + a * Complex.normSq ⟪v, x⟫_ℂ := by
      have hnorm := Complex.mul_conj ⟪v, x⟫_ℂ
      rw [mul_comm] at hnorm
      rw [hupdate, inner_add_left, map_add, inner_smul_left, inner_smul_left, hnorm]
      simp
    rw [hq]
    exact le_add_of_nonneg_right (mul_nonneg ha (Complex.normSq_nonneg _))
  · intro i j hij
    let K := (Submodule.span ℂ {v})ᗮ
    refine eigenvalues_interlace_on_hyperplane hT hS hn i j hij K ?_ ?_
    · have hd := (Submodule.span ℂ {v}).finrank_add_finrank_orthogonal
      have hline : finrank ℂ (Submodule.span ℂ {v}) ≤ 1 := by
        classical
        simpa using (finrank_span_le_card (R := ℂ) ({v} : Set E))
      change finrank ℂ (Submodule.span ℂ {v}) + finrank ℂ K = finrank ℂ E at hd
      omega
    · intro x hx
      have hx0 : ⟪v, x⟫_ℂ = 0 :=
        Submodule.mem_orthogonal_singleton_iff_inner_right.mp hx
      simp [hupdate, hx0]

end
end Jadav42427
