/- GID: D5/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/Width6/Counts/Check0
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/Width6/Counts/Check0
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/StatisticalMechanics/Potts/KingDefects/HardinA229753.result; premises=D5/S3/StatisticalMechanics/Potts/KingDefects/TwoDefectStrips/Width6/Counts/Check0.counts
   digest: Exact multiplicities of width-six class successors. -/
/-
admission_basis: open-problem-resolution (#30655; Proved)
escape_witness: none (literal classList multiplicities and T coefficients normalize; no new row-successor proposition)
count_eq_of_expansion: proof_shape=content; consumers=counts
counts: proof_shape=bind-only; consumers=Width6.Counts.Check1.counts; reason=The expanded nonnegative T rows match classList for classes 0 through 11.
-/
import D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Data
/-! Exact successor multiplicities for the first 12 classes. -/
namespace D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Counts.Check0
open D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Data

/-- Expanding nonnegative multiplicities in index order recovers the count at every index. -/
theorem count_eq_of_expansion {n : ℕ} {xs : List (Fin n)} {weights : Fin n → ℤ}
    (h : xs = (List.finRange n).flatMap (fun j => List.replicate (weights j).toNat j))
    (s : Fin n) (hn : 0 ≤ weights s) : (xs.count s : ℤ) = weights s := by
  rw [h, List.count_flatMap]
  have hsum := List.sum_map_eq_nsmul_single (l := List.finRange n) s
    (fun j => (List.replicate (weights j).toNat j).count s)
    (fun j hj _ => by simp [List.count_replicate, hj])
  rw [Function.comp_def, hsum, (List.nodup_finRange n).count_of_mem (List.mem_finRange s)]
  simpa using Int.toNat_of_nonneg hn

set_option maxRecDepth 100000 in
theorem counts : ∀ c : Fin 12, ∀ s : Fin 96,
    ((classList (⟨c.val, by omega⟩ : Fin 96)).count s : ℤ) =
      T (⟨c.val, by omega⟩ : Fin 96) s := by
  let index (c : Fin 12) : Fin 96 := ⟨c.val, by omega⟩
  have rows : ∀ c : Fin 12,
      classList (index c) =
        (List.finRange 96).flatMap (fun s => List.replicate (T (index c) s).toNat s) := by
    intro c
    fin_cases c <;> decide +kernel
  have nonnegative : ∀ (c : Fin 12) (s : Fin 96), 0 ≤ T (index c) s := by
    intro c
    fin_cases c <;> decide +kernel
  intro c s
  exact count_eq_of_expansion (rows c) s (nonnegative c s)
end D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Counts.Check0
