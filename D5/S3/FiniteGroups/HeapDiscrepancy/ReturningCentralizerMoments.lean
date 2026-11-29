/- GID: D5/S3/FiniteGroups/HeapDiscrepancy/ReturningCentralizerMoments
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/HeapDiscrepancy/ReturningCentralizerMoments
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: A consecutive window of counts of commuting stars at returning points determines the centralizer-size histogram and every star count. -/

import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Fintype.BigOperators
import Mathlib.GroupTheory.Subgroup.Centralizer

/-! Ordered commuting partners at the points selected by a power-return condition. -/
noncomputable section

open Finset
open scoped BigOperators
attribute [local instance] Classical.propDecidable

namespace D5.S3.FiniteGroups.HeapDiscrepancy.ReturningCentralizerMoments

variable (G : Type*) [Group G] [Fintype G]

/-- Possible centers of the observed star. -/
abbrev Returning (n : ℕ) := {g : G // g ^ n = 1}

/-- All partners that commute with a specified element. -/
abbrev Partners (g : G) := {h : G // Commute g h}

/-- The number of commuting partners of a group element. -/
def centralizerSize (g : G) : ℕ := Fintype.card (Partners G g)

/-- A star is a returning element and an independently chosen partner in each position. -/
def starCount (n s : ℕ) : ℕ :=
  Fintype.card ((g : Returning G n) × (Fin s → Partners G g.val))

/-- Number of full-power returns with precisely this many commuting partners. -/
def histogram (n size : ℕ) : ℕ :=
  (univ.filter fun g : Returning G n => centralizerSize G g.val = size).card

/-- Grouping the observed stars by centralizer size gives the histogram moment. -/
theorem starCount_eq_sum {n k : ℕ} (size : Fin k → ℕ) (unique : Function.Injective size)
    (covers : ∀ g : Returning G n, ∃ i, size i = centralizerSize G g.val)
    (s : ℕ) :
    starCount G n s = ∑ i, histogram G n (size i) * size i ^ s := by
  classical
  let index (g : Returning G n) := Classical.choose (covers g)
  have value (g : Returning G n) : size (index g) = centralizerSize G g.val :=
    Classical.choose_spec (covers g)
  have same (i : Fin k) :
      (univ.filter fun g : Returning G n => index g = i) =
        (univ.filter fun g : Returning G n => centralizerSize G g.val = size i) := by
    ext g
    simp only [mem_filter, mem_univ, true_and, ← value g, unique.eq_iff]
  simp only [starCount, Fintype.card_sigma, Fintype.card_fun, Fintype.card_fin]
  change (∑ g : Returning G n, centralizerSize G g.val ^ s) = _
  calc
    _ = ∑ i : Fin k, ∑ g : Returning G n with index g = i, centralizerSize G g.val ^ s :=
      (sum_fiberwise_of_maps_to (fun _ _ => mem_univ _) _).symm
    _ = _ := by
      apply sum_congr rfl
      intro i _
      calc
        _ = ∑ g : Returning G n with index g = i, size i ^ s := by
          apply sum_congr rfl
          intro g hg
          rw [← value, (mem_filter.mp hg).2]
        _ = _ := by simp [histogram, same]

variable {G} {H : Type*} [Group H] [Fintype H]

private theorem histogram_zero (n : ℕ) : histogram G n 0 = 0 := by
  classical
  have pos (g : Returning G n) : 0 < centralizerSize G g.val := by
    let _ : Nonempty (Partners G g.val) := ⟨⟨g.val, Commute.refl _⟩⟩
    exact Fintype.card_pos
  simp [histogram, fun g => (pos g).ne']

/-- A consecutive window of actual star counts determines every listed centralizer bin. -/
theorem histogram_eq_of_star_window {n k t : ℕ} (size : Fin k → ℕ)
    (unique : Function.Injective size)
    (left : ∀ g : Returning G n, ∃ i, size i = centralizerSize G g.val)
    (right : ∀ h : Returning H n, ∃ i, size i = centralizerSize H h.val)
    (agree : ∀ j : Fin k, starCount G n (t+j.val) = starCount H n (t+j.val)) :
    ∀ i : Fin k, histogram G n (size i) = histogram H n (size i) := by
  let x (i : Fin k) : ℤ := size i
  let v (i : Fin k) : ℤ := ((histogram G n (size i) : ℤ) - histogram H n (size i)) * x i ^ t
  have hx : Function.Injective x := by
    intro i j h
    dsimp [x] at h
    exact unique (by exact_mod_cast h)
  have hz : v = 0 := by
    apply Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero hx
    intro j
    have h := agree j
    rw [starCount_eq_sum G size unique left, starCount_eq_sum H size unique right] at h
    have hc : (∑ i, (histogram G n (size i) : ℤ) * x i ^ (t+j.val)) =
        ∑ i, (histogram H n (size i) : ℤ) * x i ^ (t+j.val) := by
      dsimp [x]
      exact_mod_cast h
    simpa [v, pow_add, sub_mul, mul_assoc, Finset.sum_sub_distrib] using sub_eq_zero.mpr hc
  intro i
  by_cases z : size i = 0
  · simp [z, histogram_zero]
  have h := congrFun hz i
  change ((histogram G n (size i) : ℤ) - histogram H n (size i)) * x i ^ t = 0 at h
  have nonzero : x i ≠ 0 := by
    dsimp [x]
    exact_mod_cast z
  have hd := (mul_eq_zero.mp h).resolve_right (pow_ne_zero _ nonzero)
  exact_mod_cast sub_eq_zero.mp hd

/-- The same finite window predicts the counts for every number of partners. -/
theorem starCount_eq_of_window {n k t : ℕ} (size : Fin k → ℕ)
    (unique : Function.Injective size)
    (left : ∀ g : Returning G n, ∃ i, size i = centralizerSize G g.val)
    (right : ∀ h : Returning H n, ∃ i, size i = centralizerSize H h.val)
    (agree : ∀ j : Fin k, starCount G n (t+j.val) = starCount H n (t+j.val))
    (s : ℕ) : starCount G n s = starCount H n s := by
  have bins := histogram_eq_of_star_window size unique left right agree
  simp only [starCount_eq_sum G size unique left, starCount_eq_sum H size unique right, bins]

end D5.S3.FiniteGroups.HeapDiscrepancy.ReturningCentralizerMoments
