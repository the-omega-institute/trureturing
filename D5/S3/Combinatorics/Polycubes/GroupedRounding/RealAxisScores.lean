/- GID: D5/S3/Combinatorics/Polycubes/GroupedRounding/RealAxisScores
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Polycubes/GroupedRounding/RealAxisScores
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A common vector of real axis labels realizes exactly the feasible grouped thresholds. -/
import D5.S3.Combinatorics.Polycubes.GroupedRounding.FourAxisOddRadiusOnset

namespace D5.S3.Combinatorics.Polycubes.GroupedRounding.RealAxisScores

open Finset
open D5.S3.Combinatorics.Polycubes
open GroupedRounding.FourAxisOddRadiusOnset IntervalGroupedScore IntervalRowFiber MembershipParityFill

set_option autoImplicit false

/-- Grouped real feasibility and real axis-label feasibility admit the same thresholds. -/
theorem real_score_iff_axis_labels {k m : ℕ} (M : Finset (Finset (Fin k))) (r : ℕ)
    (rows : Fin (m + 1) → ↥M) (complete : Function.Surjective rows) (s : ℝ) :
    s ∈ realScores M r rows ↔
      ∃ x : Fin k → ℝ, (∀ i, (↑(r % 2) : ℝ) ≤ x i ∧ x i ≤ (r : ℝ)) ∧
        ∀ S ∈ M, s ≤ signedAxisScore S x := by
  refine ⟨axis_labels_of_real_score M r rows complete s, ?_⟩
  rintro ⟨x, axisBox, score⟩
  let total (g : ↥(groups M)) : ℝ := ∑ i ∈ axesAt M g.val, x i
  let counts (g : ↥(groups M)) : ℝ := (total g - (low M r g : ℝ)) / 2
  have label (g : ↥(groups M)) : (low M r g : ℝ) + 2 * counts g = total g := by
    dsimp [counts]
    ring
  refine ⟨counts, ?_, ?_⟩
  · intro g
    let n := (axesAt M g.val).card
    have lowEq : (low M r g : ℝ) = (n : ℝ) * (↑(r % 2) : ℝ) := by
      rw [show low M r g = (n : ℤ) * ((r % 2 : ℕ) : ℤ) by rfl, Int.cast_mul]
      simp only [Int.cast_natCast]
    have spanEq : (n : ℝ) * (r : ℝ) = (low M r g : ℝ) + 2 * (groupCapacity r g : ℝ) := by
      exact_mod_cast (show (n : ℤ) * (r : ℤ) = low M r g +
        2 * (groupCapacity r g : ℤ) from span n r)
    have lower : (n : ℝ) * (↑(r % 2) : ℝ) ≤ total g := by
      simpa [n, total, nsmul_eq_mul] using
        sum_le_sum (s := axesAt M g.val) (fun i _ => (axisBox i).1)
    have upper : total g ≤ (n : ℝ) * (r : ℝ) := by
      simpa [n, total, nsmul_eq_mul] using
        sum_le_sum (s := axesAt M g.val) (fun i _ => (axisBox i).2)
    rw [← lowEq] at lower
    rw [spanEq] at upper
    constructor <;> linarith [label g]
  · intro j
    rw [grouped_row_as_labels]
    simp only [label]
    have bound := score (rows j).val (rows j).property
    rw [axis_score_by_groups M (rows j).val (rows j).property x,
      ← Finset.sum_attach, Finset.attach_eq_univ] at bound
    exact bound

end D5.S3.Combinatorics.Polycubes.GroupedRounding.RealAxisScores
