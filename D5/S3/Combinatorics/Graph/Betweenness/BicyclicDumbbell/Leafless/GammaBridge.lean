/- GID: D5/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/GammaBridge
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Betweenness/BicyclicDumbbell/Leafless/LeaflessIsomorphism
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Translate concordance and discordance inequalities into gamma bounds. -/

import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Leafless.BarbellCounts

open Finset MostafaPerfectReversal

namespace MostafaBarbell

noncomputable section
variable {V : Type*} [Fintype V] [LinearOrder V] {d : V → ℕ} {b : V → ℚ}

/-- Positive native denominator transfers the integer count bound to Goodman–Kruskal gamma. -/
theorem gamma_count_iff (hn : 10 ≤ Fintype.card V)
    (hpos : 0 < concordant d b + discordant d b) :
    let L := (10 - (Fintype.card V : ℝ)) / ((Fintype.card V : ℝ) - 2)
    let C := concordant d b
    let D := discordant d b
    (L ≤ gamma d b ↔ 4 * D ≤ (Fintype.card V - 6) * C) ∧
      (gamma d b = L ↔ 4 * D = (Fintype.card V - 6) * C) := by
  dsimp
  generalize hC : concordant d b = C at *
  generalize hD : discordant d b = D at *
  unfold gamma
  rw [hC,hD]
  have hnR : (10 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hn₂ : (0 : ℝ) < (Fintype.card V : ℝ) - 2 := by linarith
  have hposR : (0 : ℝ) < (C : ℝ) + D := by exact_mod_cast hpos
  have hcast : ((Fintype.card V - 6 : ℕ) : ℝ) = (Fintype.card V : ℝ) - 6 := by
    rw [Nat.cast_sub (by omega)]
    norm_num
  have hle : 4 * D ≤ (Fintype.card V - 6) * C ↔
      (4 : ℝ) * D ≤ ((Fintype.card V : ℝ) - 6) * C := by
    rw [← hcast]
    exact_mod_cast (Iff.rfl : (4 * D ≤ (Fintype.card V - 6) * C) ↔ _)
  have heq : 4 * D = (Fintype.card V - 6) * C ↔
      (4 : ℝ) * D = ((Fintype.card V : ℝ) - 6) * C := by
    rw [← hcast]
    exact_mod_cast (Iff.rfl : (4 * D = (Fintype.card V - 6) * C) ↔ _)
  rw [hle, heq, div_le_div_iff₀ hn₂ hposR, div_eq_div_iff hposR.ne' hn₂.ne']
  constructor <;> constructor <;> intro h <;> nlinarith only [h]

end
end MostafaBarbell
