/- GID: D5/S3/Geometry/AngularReadouts/TwoEdgeSupportFilter
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TwoEdgeSupportFilter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An affine two-edge transfer vanishes at its rational root, and two physical copies of each selected path give a positive support test. -/
import D5.S3.Geometry.AngularReadouts.TwoSquareTransfer

namespace D5.S3.Geometry.AngularReadouts.TwoEdgeSupportFilter
open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
set_option autoImplicit false

def intercept (i : Address) : ℚ := ∑ u : Address, coupling 2 i u

def slope (i j : Address) : ℚ := ∑ u : Address, coupling 2 i u * (coupling 2 u j - 1)

def path (i j : Address) (y : ℚ) : ℚ :=
  ∑ u : Address, coupling 2 i u * coupling (1+y) u j

theorem path_affine (i j : Address) (y : ℚ) :
    path i j y = intercept i + y * slope i j := by
  unfold path intercept slope
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  have h : coupling (1+y) u j = 1+y*(coupling 2 u j-1) := by
    unfold coupling
    ring
  rw [h]
  ring

private theorem positive_kernel (i j : Address) : 1 < coupling 2 i j := by
  let positive (a : Address) := (List.finRange 64).all fun b : Address => decide (1 < coupling 2 a b)
  have h : (List.finRange 64).all positive = true := by decide +kernel
  have row := List.all_eq_true.mp h i (by simp)
  simpa using List.all_eq_true.mp row j (by simp)

theorem slope_pos (i j : Address) : 0 < slope i j := by
  unfold slope
  apply Finset.sum_pos
  · intro u _
    exact mul_pos (lt_trans zero_lt_one (positive_kernel i u)) (sub_pos.mpr (positive_kernel u j))
  · exact Finset.univ_nonempty

def root (i j : Address) : ℚ := -intercept i / slope i j

theorem path_zero {i j : Address} (hb : slope i j ≠ 0) (y : ℚ) :
    path i j y = 0 ↔ y = root i j := by
  rw [path_affine,root,eq_div_iff hb]
  constructor <;> intro h <;> linarith

/-- Each list entry is implemented by two paths with separate middle vertices. -/
def filterWeight (i j : Address) (ys : List ℚ) : ℚ :=
  ((ys.map (path i j)).prod)^2

theorem filter_nonneg (i j : Address) (ys : List ℚ) : 0 ≤ filterWeight i j ys :=
  sq_nonneg _

theorem filter_pos (i j : Address) (ys : List ℚ) :
    0 < filterWeight i j ys ↔ root i j ∉ ys := by
  unfold filterWeight
  rw [sq_pos_iff, ne_eq, List.prod_eq_zero_iff, List.mem_map]
  simp only [path_zero (slope_pos i j).ne']
  simp

end D5.S3.Geometry.AngularReadouts.TwoEdgeSupportFilter
