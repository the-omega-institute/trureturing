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
expandCounts: proof_shape=content; consumers=count_eq_of_expansion,counts
expandCounts_spec: proof_shape=content; consumers=count_eq_of_expansion
count_eq_of_expansion: proof_shape=content; consumers=counts
counts: proof_shape=bind-only; consumers=Width6.Counts.Check1.counts; reason=The expanded nonnegative T rows match classList for classes 0 through 11.
-/
import D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Data
/-! Exact successor multiplicities for the first 12 classes. -/
namespace D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Counts.Check0
open D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Data

/-- Expand a table in index order, rejecting negative multiplicities. -/
def expandCounts {n : ℕ} (weights : Fin n → ℤ) : List (Fin n) → Option (List (Fin n))
  | [] => some []
  | i :: is =>
    match weights i with
    | .ofNat k => (expandCounts weights is).map (List.replicate k i ++ ·)
    | .negSucc _ => none

private theorem expandCounts_spec {n : ℕ} (weights : Fin n → ℤ) (indices : List (Fin n))
    (xs : List (Fin n)) (h : expandCounts weights indices = some xs) :
    (∀ i ∈ indices, 0 ≤ weights i) ∧
      xs = indices.flatMap (fun i => List.replicate (weights i).toNat i) := by
  induction indices generalizing xs with
  | nil =>
    have hx : [] = xs := by simpa [expandCounts] using h
    subst xs
    simp
  | cons i indices ih =>
    cases hi : weights i with
    | negSucc k => simp [expandCounts, hi] at h
    | ofNat k =>
      cases ht : expandCounts weights indices with
      | none => simp [expandCounts, hi, ht] at h
      | some tail =>
        obtain ⟨hn, he⟩ := ih tail ht
        have hx : List.replicate k i ++ tail = xs := by simpa [expandCounts, hi, ht] using h
        subst xs
        refine ⟨?_, by simp [hi, he]⟩
        intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · simp [hi]
        · exact hn _ hj

/-- A successful expansion recovers the count at each index. -/
theorem count_eq_of_expansion {n : ℕ} {xs : List (Fin n)} {weights : Fin n → ℤ}
    (h : expandCounts weights (List.finRange n) = some xs) (s : Fin n) :
    (xs.count s : ℤ) = weights s := by
  obtain ⟨hn, hx⟩ := expandCounts_spec weights (List.finRange n) xs h
  rw [hx, List.count_flatMap]
  have hsum := List.sum_map_eq_nsmul_single (l := List.finRange n) s
    (fun j => (List.replicate (weights j).toNat j).count s)
    (fun j hj _ => by simp [List.count_replicate, hj])
  rw [Function.comp_def, hsum, (List.nodup_finRange n).count_of_mem (List.mem_finRange s)]
  simpa using Int.toNat_of_nonneg (hn s (List.mem_finRange s))

set_option maxRecDepth 100000 in
theorem counts : ∀ c : Fin 12, ∀ s : Fin 96,
    ((classList (⟨c.val, by omega⟩ : Fin 96)).count s : ℤ) =
      T (⟨c.val, by omega⟩ : Fin 96) s := by
  let index (c : Fin 12) : Fin 96 := ⟨c.val, by omega⟩
  have rows : ∀ c : Fin 12,
      expandCounts (T (index c)) (List.finRange 96) = some (classList (index c)) := by
    intro c
    fin_cases c <;> decide +kernel
  intro c s
  exact count_eq_of_expansion (rows c) s
end D5.S3.StatisticalMechanics.Potts.KingDefects.TwoDefectStrips.Width6.Counts.Check0
