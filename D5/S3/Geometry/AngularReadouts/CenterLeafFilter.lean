/- GID: D5/S3/Geometry/AngularReadouts/CenterLeafFilter
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/CenterLeafFilter
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Doubled free leaves select the native center using only rational angular edge weights. -/
import D5.S3.Geometry.AngularReadouts.SupportExtension
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp

namespace D5.S3.Geometry.AngularReadouts.CenterLeafFilter
open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
open D5.S3.Geometry.AngularReadouts.SupportExtension (center)
set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

def rowSum (i : Address) : ℚ := ∑ j : Address, (coupling 2 i j-1)
def leaf (i : Address) (t : ℚ) : ℚ := ∑ j : Address, coupling t i j

theorem leaf_affine (i : Address) (t : ℚ) : leaf i t = 64+(t-1)*rowSum i := by
  have he (j : Address) : coupling t i j = 1+(t-1)*(coupling 2 i j-1) := by
    unfold coupling
    ring
  simp_rw [leaf,he]
  rw [Finset.sum_add_distrib,← Finset.mul_sum]
  norm_num [rowSum]

private theorem distinguish (i : Address) :
    0 < rowSum i ∧ (rowSum i = rowSum center ↔ i = center) := by
  let check (j : Address) := decide (0 < rowSum j ∧ (rowSum j = rowSum center ↔ j = center))
  have all : (List.finRange 64).all check = true := by decide +kernel
  simpa [check] using List.all_eq_true.mp all i (by simp)

def roots : List ℚ := (((List.finRange 64).filter (· != center)).map rowSum).dedup

def parameters : List ℚ := roots.map (fun s => 1 - 64 / s)

theorem count_parameters : parameters.length = 14 := by decide +kernel

private theorem leaf_zero (i : Address) {s : ℚ} (h : s ≠ 0) :
    leaf i (1-64/s) = 0 ↔ rowSum i = s := by
  rw [leaf_affine]
  field_simp [h]
  constructor <;> intro q <;> linarith

def effective (i : Address) (ts : List ℚ) : ℚ := ((ts.map (leaf i)).prod)^2

theorem positive_iff_center (i : Address) : 0 < effective i parameters ↔ i = center := by
  unfold effective parameters
  rw [sq_pos_iff,ne_eq,List.prod_eq_zero_iff]
  simp only [List.mem_map,roots,List.mem_dedup,List.mem_filter,
    List.mem_finRange,true_and,bne_iff_ne]
  constructor
  · intro h
    by_contra ne
    apply h
    exact ⟨_,⟨_,⟨i, ne,rfl⟩,rfl⟩,(leaf_zero i (distinguish i).1.ne').2 rfl⟩
  · rintro rfl ⟨_,⟨_,⟨j,hj,rfl⟩,rfl⟩,eq⟩
    exact hj ((distinguish j).2.1 ((leaf_zero center (distinguish j).1.ne').1 eq).symm)

end D5.S3.Geometry.AngularReadouts.CenterLeafFilter
