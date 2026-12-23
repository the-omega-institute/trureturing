/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/SharedBaseOverlap
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Shared base overlap for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.SupportingLine

namespace CompatibleTriangulations

open Set Filter Topology

private theorem continuous_det (a b : CTPoint) : Continuous (ctDet a b) := by
  unfold ctDet
  fun_prop

private theorem triangle_membership_iff_left (a b c x : CTPoint)
    (h : 0 < ctDet a b c) :
    x ∈ convexHull ℝ ({a,b,c} : Set CTPoint) ↔
      0 ≤ ctDet b c x ∧ 0 ≤ ctDet c a x ∧ 0 ≤ ctDet a b x := by
  rw [inTriangle_iff_oriented_sides a b c x h.ne']
  simp only [le_div_iff₀ h, zero_mul]

/-- Two nondegenerate triangles on the same side of a common base overlap
at a point off the line through the base. -/
theorem triangles_overlap_off_common_base (a b c d : CTPoint)
    (hc : 0 < ctDet a b c) (hd : 0 < ctDet a b d) :
    ∃ x ∈ convexHull ℝ ({a,b,c} : Set CTPoint) ∩ convexHull ℝ ({a,b,d} : Set CTPoint),
      0 < ctDet a b x := by
  let m : CTPoint := (1/2 : ℝ) • a + (1/2 : ℝ) • b
  let x : ℝ → CTPoint := fun t => (1-t) • m + t • c
  have base (t : ℝ) : ctDet a b (x t) = t * ctDet a b c := by
    unfold x m ctDet
    change
      (b.1-a.1) * ((1-t)*((1/2 : ℝ)*a.2+(1/2 : ℝ)*b.2)+t*c.2-a.2) -
        (b.2-a.2) * ((1-t)*((1/2 : ℝ)*a.1+(1/2 : ℝ)*b.1)+t*c.1-a.1) = _
    ring
  have midpoint (y : CTPoint) : ctDet b y m = ctDet a b y / 2 ∧
      ctDet y a m = ctDet a b y / 2 := by
    unfold m ctDet
    constructor <;>
      simp only [Prod.fst_add,Prod.snd_add,
        show ∀ k : ℝ, ∀ z : CTPoint, (k • z).1 = k*z.1 from fun _ _ => rfl,
        show ∀ k : ℝ, ∀ z : CTPoint, (k • z).2 = k*z.2 from fun _ _ => rfl] <;>
      ring
  have hx : Continuous x := by
    unfold x
    fun_prop
  have xzero : x 0 = m := by simp [x]
  have eventually_positive (u v : CTPoint) (h : 0 < ctDet u v m) :
      ∀ᶠ t in 𝓝 (0 : ℝ), 0 < ctDet u v (x t) := by
    apply ContinuousAt.eventually_lt continuousAt_const ((continuous_det u v).comp hx).continuousAt
    simpa only [Function.comp_apply, xzero] using h
  have h₁ := eventually_positive b c ((midpoint c).1 ▸ by positivity)
  have h₂ := eventually_positive c a ((midpoint c).2 ▸ by positivity)
  have h₃ := eventually_positive b d ((midpoint d).1 ▸ by positivity)
  have h₄ := eventually_positive d a ((midpoint d).2 ▸ by positivity)
  have ht : ∀ᶠ t in 𝓝[Set.Ioi (0 : ℝ)] (0 : ℝ),
      0 < t ∧ 0 < ctDet b c (x t) ∧ 0 < ctDet c a (x t) ∧
        0 < ctDet b d (x t) ∧ 0 < ctDet d a (x t) := by
    rw [eventually_nhdsWithin_iff]
    filter_upwards [h₁,h₂,h₃,h₄] with t ht₁ ht₂ ht₃ ht₄ hpos
    exact ⟨hpos,ht₁,ht₂,ht₃,ht₄⟩
  obtain ⟨t,htpos,ht₁,ht₂,ht₃,ht₄⟩ := ht.exists
  have htbase : 0 < ctDet a b (x t) := by
    rw [base t]
    exact mul_pos htpos hc
  exact ⟨x t, ⟨(triangle_membership_iff_left a b c (x t) hc).mpr ⟨ht₁.le,ht₂.le,htbase.le⟩,
    (triangle_membership_iff_left a b d (x t) hd).mpr ⟨ht₃.le,ht₄.le,htbase.le⟩⟩, htbase⟩

end CompatibleTriangulations
