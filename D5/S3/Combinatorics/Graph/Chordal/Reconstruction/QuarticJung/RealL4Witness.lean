/- GID: D5/S3/Combinatorics/Graph/Chordal/Reconstruction/QuarticJung/RealL4Witness
   generality: G
   mirror-B: none(waiver:covered-by-j4-l4-exact-and-quantum-separation-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The ordered-pair coordinate cloud attains the sharp quartic Jung ratio. -/

import D5.S3.Combinatorics.Graph.Chordal.Reconstruction.QuarticJung.RealL4Distance
import Mathlib.Tactic.NormNum

/-! # The ordered-pair cloud in twelve real coordinates -/

namespace SimpleGraph.QuarticJung

open LpHullGap (CoordinateSpace)

private def firstIndex (t : Fin 12) : Fin 4 :=
  ⟨t.val / 3, by omega⟩

private def secondIndex (t : Fin 12) : Fin 4 :=
  (firstIndex t).succAbove ⟨t.val % 3, by omega⟩

private def coordinate (i : Fin 4) (t : Fin 12) : ℤ :=
  (if i = firstIndex t then 1 else 0) - (if i = secondIndex t then 1 else 0)

private theorem coordinate_pair_bijective :
    Function.Bijective (fun t : Fin 12 =>
      (⟨(firstIndex t, secondIndex t), Fin.succAbove_ne _ _ |>.symm⟩ :
        {p : Fin 4 × Fin 4 // p.1 ≠ p.2})) := by
  decide

set_option maxRecDepth 4096 in
private theorem coordinate_fourth_sum :
    ∀ i : Fin 4, (∑ t : Fin 12, coordinate i t ^ 4) = 6 := by
  decide

set_option maxRecDepth 4096 in
private theorem coordinate_pair_fourth_sum :
    ∀ i j : Fin 4, i ≠ j → (∑ t : Fin 12, (coordinate i t - coordinate j t) ^ 4) = 40 := by
  decide

set_option maxRecDepth 4096 in
private theorem coordinate_cube_sum :
    ∀ t : Fin 12, (∑ i : Fin 4, coordinate i t ^ 3) = 0 := by
  decide

private theorem quartic_tangent (x z : ℝ) : x ^ 4 - 4 * x ^ 3 * z ≤ (x - z) ^ 4 := by
  calc
    x ^ 4 - 4 * x ^ 3 * z =
        (x - z) ^ 4 - z ^ 2 * ((z - 2 * x) ^ 2 + 2 * x ^ 2) := by ring
    _ ≤ (x - z) ^ 4 := sub_le_self _ (by positivity)

/-- The four rows on ordered pairs of distinct labels have norm power six,
pair-distance power forty, and ambient radius power six attained at zero. -/
theorem exists_real_l4_witness :
    ∃ X : Fin 4 → CoordinateSpace 4 12,
      (∀ i j, i ≠ j → ‖X i - X j‖ ^ 4 = 40) ∧
      (∀ i, ‖X i‖ ^ 4 = 6) ∧
      ∀ z : CoordinateSpace 4 12, ∃ i, 6 ≤ ‖X i - z‖ ^ 4 := by
  let X : Fin 4 → CoordinateSpace 4 12 :=
    fun i => WithLp.toLp _ (fun t => (coordinate i t : ℝ))
  have w (i : Fin 4) (t : Fin 12) : X i t = (coordinate i t : ℝ) := rfl
  have hrow (i : Fin 4) : (∑ t : Fin 12, (coordinate i t : ℝ) ^ 4) = 6 := by
    exact_mod_cast coordinate_fourth_sum i
  have hcol (t : Fin 12) : (∑ i : Fin 4, (coordinate i t : ℝ) ^ 3) = 0 := by
    exact_mod_cast coordinate_cube_sum t
  have hcost (i : Fin 4) (z : CoordinateSpace 4 12) :
      ‖X i - z‖ ^ 4 = ∑ t : Fin 12, ((coordinate i t : ℝ) - z t) ^ 4 := by
    rw [← quarticDistance_eq_norm_pow]
    simp only [quarticDistance, w]
  refine ⟨X, ?_, ?_, ?_⟩
  · intro i j hij
    rw [hcost]
    simp only [w]
    exact_mod_cast coordinate_pair_fourth_sum i j hij
  · intro i
    rw [← sub_zero (X i), hcost]
    simpa using hrow i
  · intro z
    have hsite (i : Fin 4) :
        6 - ∑ t : Fin 12, 4 * (coordinate i t : ℝ) ^ 3 * z t ≤ ‖X i - z‖ ^ 4 := by
      rw [hcost, ← hrow i, ← Finset.sum_sub_distrib]
      exact Finset.sum_le_sum fun t _ => quartic_tangent _ _
    have hsum : (24 : ℝ) ≤ ∑ i : Fin 4, ‖X i - z‖ ^ 4 := by
      have h := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (Fin 4))) => hsite i
      rw [Finset.sum_sub_distrib, Finset.sum_comm] at h
      have hbalance (t : Fin 12) :
          (∑ i : Fin 4, 4 * (coordinate i t : ℝ) ^ 3 * z t) = 0 := by
        rw [← Finset.sum_mul, ← Finset.mul_sum, hcol]
        ring
      norm_num [hbalance] at h
      exact h
    by_contra! h
    have hlt := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin 4)))
      Finset.univ_nonempty (fun i _ => h i)
    norm_num at hlt
    exact (not_lt_of_ge hsum) hlt

end SimpleGraph.QuarticJung
