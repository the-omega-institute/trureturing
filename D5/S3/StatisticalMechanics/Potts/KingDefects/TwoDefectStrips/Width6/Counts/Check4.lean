/- GID: D5/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/Width6/Counts/Check4
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/Width6/Counts/Check4
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/StatisticalMechanics/Potts/KingDefects/HardinA229753.result; premises=D5/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/Width6/Counts/Check4.counts
   digest: Exact multiplicities of width-six class successors. -/
/-
admission_basis: open-problem-resolution (#30655; Proved)
escape_witness: none (literal classList multiplicities and T coefficients normalize; no new row-successor proposition)
own_counts: proof_shape=bind-only; consumers=counts; reason=The expanded nonnegative T rows match classList for classes 48 through 59.
counts: proof_shape=bind-only; consumers=Width6.Counts.Check5.counts; reason=After inlining own_counts, combines the preceding range with literal normalization for classes 48 through 59.
-/
import D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Data
import D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Counts.Check3
/-! Exact successor multiplicities for the first 60 classes. -/
namespace D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Counts.Check4
open D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Data
set_option maxRecDepth 100000 in
private theorem own_counts : ∀ c : Fin 12, ∀ s : Fin 96,
    ((classList (⟨48+c.val, by omega⟩ : Fin 96)).count s : ℤ) =
      T (⟨48+c.val, by omega⟩ : Fin 96) s := by
  let index (c : Fin 12) : Fin 96 := ⟨48+c.val, by omega⟩
  have rows : ∀ c : Fin 12,
      classList (index c) =
        (List.finRange 96).flatMap (fun s => List.replicate (T (index c) s).toNat s) := by
    intro c
    fin_cases c <;> decide +kernel
  have nonnegative : ∀ (c : Fin 12) (s : Fin 96), 0 ≤ T (index c) s := by
    intro c
    fin_cases c <;> decide +kernel
  intro c s
  exact Check0.count_eq_of_expansion (rows c) s (nonnegative c s)
set_option maxRecDepth 100000 in
theorem counts : ∀ c : Fin 60, ∀ s : Fin 96,
    ((classList (⟨c.val, by omega⟩ : Fin 96)).count s : ℤ) =
      T (⟨c.val, by omega⟩ : Fin 96) s := by
  intro c s
  by_cases hi : c.val < 48
  · exact Check3.counts ⟨c.val, hi⟩ s
  · have h := own_counts ⟨c.val - 48, by omega⟩ s
    have he : 48 + (c.val - 48) = c.val := by omega
    simpa only [he] using h
end D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Counts.Check4
