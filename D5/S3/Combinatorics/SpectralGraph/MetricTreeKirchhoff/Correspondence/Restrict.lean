/- GID: D5/S3/Combinatorics/SpectralGraph/MetricTreeKirchhoff/Correspondence/Restrict
   generality: G
   mirror-B: none(waiver:proof-helper-in-main-import-closure)
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Metric-tree Kirchhoff proof of Question 9.2: Restrict. -/

import D5.S3.Combinatorics.SpectralGraph.MetricTreeKirchhoff.Correspondence.Decomp

set_option autoImplicit false
noncomputable section
open Set SimpleGraph PinedaMetric PinedaGeometry
open scoped Sym2 BigOperators
namespace Pineda42339.CauchyEdge

def restrict {k L : ℝ} (e : CauchyEdge k L) (x l : ℝ)
    (hx : 0 ≤ x) (hL : x + l ≤ L) : CauchyEdge k l where
  value t := e.value (x + t)
  velocity t := e.velocity (x + t)
  valueDeriv t ht := by
    have hm : MapsTo (fun s : ℝ => x + s) (Icc 0 l) (Icc 0 L) := fun s hs =>
      ⟨by linarith [hs.1],by linarith [hs.2]⟩
    simpa only [mul_one, Function.comp_def] using
      (e.valueDeriv _ (hm ht)).comp t (((hasDerivAt_id t).const_add x).hasDerivWithinAt) hm
  velocityDeriv t ht := by
    have hm : MapsTo (fun s : ℝ => x + s) (Icc 0 l) (Icc 0 L) := fun s hs =>
      ⟨by linarith [hs.1],by linarith [hs.2]⟩
    simpa only [mul_one, Function.comp_def] using
      (e.velocityDeriv _ (hm ht)).comp t (((hasDerivAt_id t).const_add x).hasDerivWithinAt) hm

def flip {k L : ℝ} (e : CauchyEdge k L) : CauchyEdge k L where
  value t := e.value (L-t)
  velocity t := -e.velocity (L-t)
  valueDeriv t ht := by
    have hm : MapsTo (fun s : ℝ => L-s) (Icc 0 L) (Icc 0 L) := fun s hs =>
      ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
    convert (e.valueDeriv _ (hm ht)).comp t (((hasDerivAt_id t).const_sub L).hasDerivWithinAt) hm using 1
    all_goals first | rfl | dsimp; ring
  velocityDeriv t ht := by
    have hm : MapsTo (fun s : ℝ => L-s) (Icc 0 L) (Icc 0 L) := fun s hs =>
      ⟨sub_nonneg.mpr hs.2,sub_le_self _ hs.1⟩
    convert ((e.velocityDeriv _ (hm ht)).comp t (((hasDerivAt_id t).const_sub L).hasDerivWithinAt) hm).neg using 1
    all_goals first | rfl | dsimp; ring

@[simp] theorem flip_state {k L : ℝ} (e : CauchyEdge k L) (t : ℝ) :
    e.flip.state (L-t) = (e.value t, -e.velocity t) := by
  simp [flip,state]

theorem flip_flip {k L : ℝ} (e : CauchyEdge k L) : e.flip.flip = e := by
  cases e
  simp [flip, sub_sub_cancel]

end Pineda42339.CauchyEdge
