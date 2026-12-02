/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5ThreeRowMinimumObstruction
   generality: S
   mirror-B: D5/B/S3/Combinatorics/Graph/Chordal/Reconstruction/IntegralU5ThreeRowMinimumObstruction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact minimum obstruction size three for common length-three right fits in integral U5. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.TwoRowFit
import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.IntegralU5.ThreeRowObstruction

set_option autoImplicit false

namespace IntegralU5.MinimumObstruction

theorem horiz_l1_le_wordLen {k : ℕ} {X : U5} (hX : HasWordLenLe k X) :
    horizontalNorm X ≤ (k : ℤ) := IntegralU5.horiz_l1_le_wordLen hX

theorem two_rows_admit_length_three_fit {X Y : U5} (hXY : WordDistLe 6 X Y) :
    ∃ Z : U5, HasWordLenLe 3 (X * Z) ∧ HasWordLenLe 3 (Y * Z) :=
  IntegralU5.two_rows_admit_length_three_fit hXY

theorem three_row_witness_pairwise_dist_le_six :
    WordDistLe 6 A B ∧ WordDistLe 6 A C ∧ WordDistLe 6 B C :=
  IntegralU5.three_row_witness_pairwise_dist_le_six

theorem three_row_witness_no_length_three_fit :
    ¬ ∃ Z : U5, HasWordLenLe 3 (A * Z) ∧ HasWordLenLe 3 (B * Z) ∧ HasWordLenLe 3 (C * Z) :=
  IntegralU5.three_row_witness_no_length_three_fit

/-- Every family of at most two rows fits, and three explicit rows obstruct a common fit. -/
theorem integral_u5_min_obstruction_size_three :
    (∀ n : ℕ, n ≤ 2 → ∀ X : Fin n → U5, (∀ i j, WordDistLe 6 (X i) (X j)) →
      ∃ Z : U5, ∀ i, HasWordLenLe 3 (X i * Z)) ∧
    (∃ X : Fin 3 → U5, (∀ i j, WordDistLe 6 (X i) (X j)) ∧
      ¬ ∃ Z : U5, ∀ i, HasWordLenLe 3 (X i * Z)) := by
  constructor
  · intro n hn X h
    have hcases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact ⟨1, fun i => Fin.elim0 i⟩
    · refine ⟨(X 0)⁻¹, ?_⟩
      intro i
      fin_cases i
      simpa using wordLen_one 3
    · obtain ⟨Z, h₀, h₁⟩ := two_rows_admit_length_three_fit (h 0 1)
      refine ⟨Z, ?_⟩
      intro i
      fin_cases i <;> first | exact h₀ | exact h₁
  · let X : Fin 3 → U5 := ![A, B, C]
    obtain ⟨hAB, hAC, hBC⟩ := three_row_witness_pairwise_dist_le_six
    refine ⟨X, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j
      all_goals
        first
        | exact hAB
        | exact hAC
        | exact hBC
        | exact (wordDist_symm _ _ _).1 hAB
        | exact (wordDist_symm _ _ _).1 hAC
        | exact (wordDist_symm _ _ _).1 hBC
        | simp [X, WordDistLe, wordLen_one]
    · rintro ⟨Z, h⟩
      exact three_row_witness_no_length_three_fit ⟨Z, h 0, h 1, h 2⟩

end IntegralU5.MinimumObstruction
