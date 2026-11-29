/- GID: D5/S3/CharacterSums/DirichletCompletion
   generality: G
   mirror-B: D5/B/S3/CharacterSums/DirichletCompletion
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Modulus-normalized Dirichlet completions satisfy symmetry and global growth bounds. -/

import D5.S3.CharacterSums.DirichletZeroBounds

set_option autoImplicit false
set_option relaxedAutoImplicit false
noncomputable section
open Complex Set
open D5.S3.CharacterSums.DirichletTrivialZeros

namespace D5.S3.CharacterSums.DirichletCompletion

/-- Nonprincipal completions have finite order at every point, and positive order at zeros. -/
theorem completion_zero_order {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q)
    (hne : χ ≠ 1) (ρ : ℂ) : analyticOrderAt (completion χ) ρ ≠ ⊤ ∧
      (completion χ ρ = 0 ↔ 0 < analyticOrderNatAt (completion χ) ρ) := by
  have ha := (differentiable_completion χ hne).analyticAt
  have hn := completion_ne_zero_of_one_le_re χ (s := 2) (.inl hne) (by norm_num)
  have han : AnalyticOnNhd ℂ (completion χ) Set.univ := fun z _ => ha z
  have hf : analyticOrderAt (completion χ) ρ ≠ ⊤ :=
    han.analyticOrderAt_ne_top_of_isPreconnected
      isPreconnected_univ (mem_univ 2) (mem_univ ρ)
      (by rw [(ha 2).analyticOrderAt_eq_zero.mpr hn]; simp)
  refine ⟨hf, ?_⟩
  rw [Nat.pos_iff_ne_zero, analyticOrderNatAt, ne_eq, ENat.toNat_eq_zero]
  simp only [not_or, hf, not_false_eq_true, and_true]
  exact (ha ρ).analyticOrderAt_ne_zero.symm

end D5.S3.CharacterSums.DirichletCompletion
