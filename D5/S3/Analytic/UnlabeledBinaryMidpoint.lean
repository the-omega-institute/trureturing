/- GID: D5/S3/Analytic/UnlabeledBinaryMidpoint
   generality: G
   mirror-B: D5/B/S3/Analytic/UnlabeledBinaryMidpoint
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   digest: synchronize unlabeled binary observations by midpoint readings -/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace D5.S3.Analytic.UnlabeledBinaryMidpoint

/-- Smaller of the two probabilities at an unlabeled binary detector. -/
def folded (p : ℝ) : ℝ := min p (1 - p)

/-- Each single read identifies one pair of complementary probabilities. -/
theorem folded_eq_iff (p u : ℝ) : folded p = folded u ↔ p = u ∨ p + u = 1 := by
  unfold folded
  grind

/-- Agreement at both endpoints and their physical equal mixture forces one common label. -/
theorem binary_midpoint_iff (p q u v : ℝ) :
    (folded p = folded u ∧ folded q = folded v ∧ folded ((p+q)/2) = folded ((u+v)/2)) ↔
      (p = u ∧ q = v) ∨ (p+u = 1 ∧ q+v = 1) := by
  simp only [folded_eq_iff]
  grind

/-- Swapping one label changes the midpoint reading by precisely the smaller endpoint bias. -/
theorem mixed_midpoint_gap (p q : ℝ) :
    |folded ((p+q)/2) - folded ((p+(1-q))/2)| = min |p-1/2| |q-1/2| := by
  simp only [folded, abs_eq_max_neg]
  grind

/-- A noncentral anchor synchronizes a family using just its pairwise mixtures with the anchor. -/
theorem anchor_midpoints_iff {I : Type*} (p u : I → ℝ) (i : I) (hi : p i + p i ≠ 1) :
    ((∀ j, folded (p j) = folded (u j)) ∧
      (∀ j, folded ((p i+p j)/2) = folded ((u i+u j)/2))) ↔
      ((∀ j, p j = u j) ∨ (∀ j, p j + u j = 1)) := by
  constructor
  · intro h
    have pairs := fun j => (binary_midpoint_iff (p i) (p j) (u i) (u j)).mp
      ⟨h.1 i, h.1 j, h.2 j⟩
    rcases (folded_eq_iff (p i) (u i)).mp (h.1 i) with same | swapped
    · left
      intro j
      rcases pairs j with pair | pair
      · exact pair.2
      · exact (hi (by linarith only [same, pair.1])).elim
    · right
      intro j
      rcases pairs j with pair | pair
      · exact (hi (by linarith only [swapped, pair.1])).elim
      · exact pair.2
  · intro h
    have pairs := fun j => (binary_midpoint_iff (p i) (p j) (u i) (u j)).mpr
      (h.elim (fun same => Or.inl ⟨same i, same j⟩)
        (fun sw => Or.inr ⟨sw i, sw j⟩))
    exact ⟨fun j => (pairs j).2.1, fun j => (pairs j).2.2⟩


/-- The anchor already has an endpoint reading, so only pairs with distinct probes are required. -/
theorem anchor_distinct_midpoints_iff {I : Type*} (p u : I → ℝ) (i : I) (hi : p i + p i ≠ 1) :
    ((∀ j, folded (p j) = folded (u j)) ∧
      (∀ j, j ≠ i → folded ((p i+p j)/2) = folded ((u i+u j)/2))) ↔
      ((∀ j, p j = u j) ∨ (∀ j, p j + u j = 1)) := by
  rw [← anchor_midpoints_iff p u i hi]
  constructor
  · rintro ⟨endpoints, midpoints⟩
    refine ⟨endpoints, fun j => ?_⟩
    by_cases hj : j = i
    · subst j
      simpa only [add_self_div_two] using endpoints i
    · exact midpoints j hj
  · rintro ⟨endpoints, midpoints⟩
    exact ⟨endpoints, fun j _ => midpoints j⟩

end D5.S3.Analytic.UnlabeledBinaryMidpoint
