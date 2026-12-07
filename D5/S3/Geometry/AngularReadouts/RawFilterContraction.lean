/- GID: D5/S3/Geometry/AngularReadouts/RawFilterContraction
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/RawFilterContraction
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Summing the independent internal angular addresses in doubled paths gives their squared path filter. -/
import D5.S3.Geometry.AngularReadouts.TwoEdgeSupportFilter
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace D5.S3.Geometry.AngularReadouts.RawFilterContraction
open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
open D5.S3.Geometry.AngularReadouts.TwoEdgeSupportFilter
set_option autoImplicit false

/-- Edge-product weight with fixed terminal addresses and one private address per path. -/
def edgeProduct (i j : Address) (ys : List ℚ) (a : Fin ys.length → Address) : ℚ :=
  ∏ u, coupling 2 i (a u) * coupling (1 + ys.get u) (a u) j

/-- The original rational sum, with both copies of every intermediate address free. -/
def rawSum (i j : Address) (ys : List ℚ) : ℚ :=
  ∑ a : Fin ys.length → Address, ∑ b : Fin ys.length → Address,
    edgeProduct i j ys a * edgeProduct i j ys b

private theorem path_product (i j : Address) (ys : List ℚ) :
    (∑ a, edgeProduct i j ys a) = (ys.map (path i j)).prod := by
  unfold edgeProduct
  let f (u : Fin ys.length) (x : Address) := coupling 2 i x * coupling (1 + ys.get u) x j
  change (∑ a : Fin ys.length → Address, ∏ u, f u (a u)) = _
  rw [← Fintype.prod_sum f]
  change (∏ u : Fin ys.length, path i j (ys.get u)) = _
  have hm := List.map_ofFn (f := fun u : Fin ys.length => ys.get u) (g := path i j)
  rw [← List.prod_ofFn]
  change (List.ofFn (path i j ∘ ys.get)).prod = _
  rw [← hm]
  simp

/-- A direct contraction identity over the original physical edges. -/
theorem raw_eq_filter (i j : Address) (ys : List ℚ) :
    rawSum i j ys = filterWeight i j ys := by
  unfold rawSum filterWeight
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul,path_product,pow_two]

theorem raw_positive (i j : Address) (ys : List ℚ) :
    0 < rawSum i j ys ↔ root i j ∉ ys := by
  rw [raw_eq_filter,filter_pos]

end D5.S3.Geometry.AngularReadouts.RawFilterContraction
