/- GID: D5/S3/QuantumBounds/Designs/StratifiedTightFrames/Problem43
   generality: G
   mirror-B: D5/B/S3/QuantumBounds/Designs/StratifiedTightFrames/Problem43
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Eventual real and complex SUNTF existence for every N ≥ D > 1. -/

import D5.S3.QuantumBounds.Designs.StratifiedTightFrames.Assembly
import D5.S3.QuantumBounds.Designs.StratifiedTightFrames.Boundary

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped BigOperators InnerProductSpace Matrix

namespace D5.S3.QuantumBounds.Designs.StratifiedTightFrames.Problem43

/- proof_shape: result: content
   admission_basis: open-problem-resolution (#40737; Proved) -/

/-- Brinkley–Fickus–Jasper–Mixon, arXiv:2610.05302v1, Problem 4.3.
A common positive threshold works over both fields, with the target of Theorem 4.1(a). -/
private theorem eventual_suntf_real_complex {D N : ℕ} (hD : 1 < D) (hDN : D ≤ N) :
    ∃ R₀ : ℕ, 0 < R₀ ∧ ∀ R ≥ R₀,
      (∃ A : Fin R → Frames ℝ D N, IsSUNTF A) ∧
      (∃ A : Fin R → Frames ℂ D N, IsSUNTF A) := by
  by_cases hsquare : N = D
  · subst N
    refine ⟨1, by decide, fun R hR => ?_⟩
    obtain ⟨A, hA⟩ := exists_suntf_square (𝕜 := ℝ) (by omega : 0 < D)
      (by omega : 0 < R)
    exact ⟨⟨A, hA⟩, ⟨fun r => complexify (A r), isSUNTF_complexify hA⟩⟩
  by_cases hsimplex : N = D + 1
  · subst N
    refine ⟨1, by decide, fun R hR => ?_⟩
    obtain ⟨A, hA⟩ := exists_suntf_real_simplex (by omega : 0 < D) (by omega : 0 < R)
    exact ⟨⟨A, hA⟩, ⟨fun r => complexify (A r), isSUNTF_complexify hA⟩⟩
  by_cases hhalf : D ≤ N - D
  · exact eventual_suntf_real_complex_of_smaller_untf hD (by omega)
      (exists_realFrame (by omega) hhalf)
  · have hcompl : 1 < N - D := by omega
    have hsmall : N - D ≤ N - (N - D) := by omega
    obtain ⟨R₀, hR₀, hexists⟩ :=
      eventual_suntf_real_complex_of_smaller_untf hcompl (by omega)
        (exists_realFrame (by omega) hsmall)
    refine ⟨R₀, hR₀, fun R hR => ?_⟩
    obtain ⟨A, hA⟩ :=
      (exists_realSUNTF_iff_complement (R := R) (by omega : 0 < D)
        (by omega : D < N)).mpr (hexists R hR).1
    exact ⟨⟨A, hA⟩, ⟨fun r => complexify (A r), isSUNTF_complexify hA⟩⟩

variable {𝕜 : Type*} [RCLike 𝕜]
variable {D N R : ℕ}

/-- Definition 3.2 on the coordinate spaces over the chosen field. -/
def Definition32 (φ : Fin R → Fin N → EuclideanSpace 𝕜 (Fin D)) : Prop :=
  0 < N ∧ 0 < R ∧ 0 < D ∧
    (∀ r, (∀ i, ‖φ r i‖ = 1) ∧
      ∃ c : ℝ, 0 < c ∧ ∀ x : EuclideanSpace 𝕜 (Fin D),
        (∑ i, ‖⟪φ r i, x⟫_𝕜‖ ^ 2) = c * ‖x‖ ^ 2) ∧
    ∃ Λ : ℝ, 0 ≤ Λ ∧ ∀ i j : Fin N, i ≠ j →
      (1 / (R : ℝ)) * (∑ r, ‖⟪φ r i, φ r j⟫_𝕜‖ ^ 2) = Λ

private theorem columns_satisfy_definition32_with_welch (hD : 1 < D) (hDN : D ≤ N)
    {A : Fin R → Frames 𝕜 D N} (hA : IsSUNTF A) :
    Definition32 (fun r i => column (A r) i) ∧
      ∀ i j : Fin N, i ≠ j →
        (1 / (R : ℝ)) *
          (∑ r, ‖⟪column (A r) i, column (A r) j⟫_𝕜‖ ^ 2) =
          ((N : ℝ) - D) / ((D : ℝ) * ((N : ℝ) - 1)) := by
  have hDpos : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  have hNpos : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hNgt : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
  have hle : (D : ℝ) ≤ N := by exact_mod_cast hDN
  have hwelch : ∀ i j : Fin N, i ≠ j →
      (1 / (R : ℝ)) *
        (∑ r, ‖⟪column (A r) i, column (A r) j⟫_𝕜‖ ^ 2) =
        ((N : ℝ) - D) / ((D : ℝ) * ((N : ℝ) - 1)) := by
    intro i j hij
    simpa only [sqGram_eq_inner, target, div_eq_mul_inv,
      one_mul, mul_comm ((R : ℝ)⁻¹)] using hA.2.2 i j hij
  refine ⟨⟨by omega, hA.1, by omega, ?_, ?_⟩, hwelch⟩
  · intro r
    obtain ⟨hunit, htight⟩ := untf_columns (A r) (hA.2.1 r)
    exact ⟨hunit, (N : ℝ) / D, div_pos hNpos hDpos, htight⟩
  · exact ⟨((N : ℝ) - D) / ((D : ℝ) * ((N : ℝ) - 1)),
      div_nonneg (sub_nonneg.mpr hle) (mul_nonneg hDpos.le (sub_pos.mpr hNgt).le),
      hwelch⟩

/-- Problem 4.3 in vector form, with the common threshold and the explicit Welch value. -/
theorem result {D N : ℕ} (hD : 1 < D) (hDN : D ≤ N) :
    ∃ R₀ : ℕ, 0 < R₀ ∧ ∀ R : ℕ, R₀ ≤ R →
      (∃ φ : Fin R → Fin N → EuclideanSpace ℝ (Fin D), Definition32 φ ∧
        ∀ i j : Fin N, i ≠ j →
          (1 / (R : ℝ)) * (∑ r, ‖⟪φ r i, φ r j⟫_ℝ‖ ^ 2) =
            ((N : ℝ) - D) / ((D : ℝ) * ((N : ℝ) - 1))) ∧
      (∃ φ : Fin R → Fin N → EuclideanSpace ℂ (Fin D), Definition32 φ ∧
        ∀ i j : Fin N, i ≠ j →
          (1 / (R : ℝ)) * (∑ r, ‖⟪φ r i, φ r j⟫_ℂ‖ ^ 2) =
            ((N : ℝ) - D) / ((D : ℝ) * ((N : ℝ) - 1))) := by
  obtain ⟨R₀, hR₀, h⟩ := eventual_suntf_real_complex hD hDN
  refine ⟨R₀, hR₀, fun R hR => ?_⟩
  obtain ⟨⟨A, hA⟩, ⟨B, hB⟩⟩ := h R hR
  exact ⟨⟨fun r i => column (A r) i,
    columns_satisfy_definition32_with_welch hD hDN hA⟩,
    ⟨fun r i => column (B r) i, columns_satisfy_definition32_with_welch hD hDN hB⟩⟩

end D5.S3.QuantumBounds.Designs.StratifiedTightFrames.Problem43
