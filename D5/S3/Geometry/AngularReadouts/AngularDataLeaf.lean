/- GID: D5/S3/Geometry/AngularReadouts/AngularDataLeaf
   generality: I
   mirror-B: D5/B/S3/Geometry/AngularReadouts/AngularDataLeaf
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: An angular free leaf consumes the sole data parameter and a fixed readout table converts its affine response to one or the input. -/
import D5.S3.Geometry.AngularReadouts.AngularTileStar
import D5.S3.Geometry.AngularReadouts.CenterLeafFilter

namespace D5.S3.Geometry.AngularReadouts.AngularDataLeaf
open D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
open D5.S3.Geometry.AngularReadouts.CenterLeafFilter
open D5.S3.Geometry.AngularReadouts.ReadoutTable
open D5.S3.Geometry.AngularReadouts.AngularTileStar
open Finset
set_option autoImplicit false
set_option maxRecDepth 65536

private def s₀ := rowSum 63
private def s₁ := rowSum 1

private theorem slopes : s₀ ≠ s₁ := by decide +kernel

private theorem row_at (i : Address) :
    (angle i = c → rowSum i = s₀) ∧ (angle i = r → rowSum i = s₁) := by
  revert i
  decide +kernel

private def u (b : Bool) : ℚ := (s₁/64 - b.toNat)/(s₁-s₀)
private def v (b : Bool) : ℚ := (b.toNat - s₀/64)/(s₁-s₀)

private def coeff (a z : ℚ) : ℚ :=
  if z = c then u (bit a) else if z = r then v (bit a)/6 else 0

/-- The readout table is fixed. The parameter x occurs only on the edge
from the private site j to the free site summed in leaf. -/
def data (i : Address) (x : ℚ) : ℚ :=
  ∑ j : Address, (∏ a ∈ values, ∏ z ∈ values, cell a z (coeff a z) i j) * leaf j x

theorem data_eq (i : Address) (x : ℚ) :
    data i x = if bit (angle i) then x else 1 := by
  let b := bit (angle i)
  have term (j : Address) : coeff (angle i) (angle j) * leaf j x =
      (if angle j = c then u b * (64+(x-1)*s₀) else 0) +
      (if angle j = r then v b/6 * (64+(x-1)*s₁) else 0) := by
    by_cases hc : angle j = c
    · simp [coeff,hc,native_counts.1,leaf_affine,(row_at j).1 hc,b]
    · by_cases hr : angle j = r
      · simp [coeff,hr,Ne.symm native_counts.1,leaf_affine,(row_at j).2 hr,b]
      · simp [coeff,hc,hr]
  simp only [data,table_eq,term,Finset.sum_add_distrib,Finset.sum_ite,Finset.sum_const,
    nsmul_eq_mul,native_counts.2.2.1,native_counts.2.2.2]
  change _ = if b then x else 1
  cases b <;> simp [u,v] <;> field_simp [sub_ne_zero.mpr (Ne.symm slopes)] <;> ring

end D5.S3.Geometry.AngularReadouts.AngularDataLeaf
