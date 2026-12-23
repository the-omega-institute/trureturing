/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/TriangleSigns
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Triangle signs for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Model
import Mathlib.Analysis.Convex.Join
import Mathlib.Tactic

namespace CompatibleTriangulations

open Set

private theorem fst_real_smul (r : ℝ) (q : CTPoint) :
    (r • q).1 = r * q.1 := rfl

private theorem snd_real_smul (r : ℝ) (q : CTPoint) :
    (r • q).2 = r * q.2 := rfl

theorem ctDet_pos_cyclic (a b c : CTPoint) :
    ctDet b c a = ctDet a b c := by
  unfold ctDet
  ring

private theorem det_barycentric (a b c x : CTPoint)
    (u v w : ℝ) (hs : u + v + w = 1)
    (hx : u • a + v • b + w • c = x) :
    ctDet b c x = u * ctDet a b c ∧
    ctDet c a x = v * ctDet a b c ∧
    ctDet a b x = w * ctDet a b c := by
  subst x
  have hw : w = 1 - u - v := by linarith
  subst w
  simp only [ctDet, Prod.fst_add, Prod.snd_add, fst_real_smul, snd_real_smul]
  constructor
  · ring
  constructor <;> ring

private theorem reconstructed_coordinates (a b c x : CTPoint)
    (h : ctDet a b c ≠ 0) :
    (ctDet b c x / ctDet a b c) • a +
      (ctDet c a x / ctDet a b c) • b +
      (ctDet a b x / ctDet a b c) • c = x := by
  apply Prod.ext
  all_goals
    simp only [Prod.fst_add, Prod.snd_add, fst_real_smul, snd_real_smul]
    field_simp [h]
    unfold ctDet
    ring

private theorem sum_det (a b c x : CTPoint) :
    ctDet b c x + ctDet c a x + ctDet a b x = ctDet a b c := by
  unfold ctDet
  ring

theorem inTriangle_iff_barycentric (a b c x : CTPoint) :
    x ∈ convexHull ℝ ({a,b,c} : Set CTPoint) ↔
      ∃ u v w : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ 0 ≤ w ∧
        u + v + w = 1 ∧ u • a + v • b + w • c = x := by
  rw [convexHull_insert (by exact insert_nonempty b {c}), convexHull_pair]
  constructor
  · intro hx
    rw [convexJoin_singleton_left, mem_iUnion] at hx
    obtain ⟨y, hy⟩ := hx
    rw [mem_iUnion] at hy
    obtain ⟨hy, hxy⟩ := hy
    obtain ⟨s,t,hs,ht,hst,rfl⟩ := hy
    obtain ⟨u,v,hu,hv,huv,hx⟩ := hxy
    refine ⟨u, v*s, v*t, hu, mul_nonneg hv hs, mul_nonneg hv ht, ?_, ?_⟩
    · nlinarith [congrArg (fun z : ℝ => v*z) hst]
    · rw [← hx, smul_add, smul_smul, smul_smul, add_assoc]
  · rintro ⟨u,v,w,hu,hv,hw,hsum,hx⟩
    rcases eq_or_lt_of_le (add_nonneg hv hw) with h | h
    · have hv0 : v = 0 := by linarith
      have hw0 : w = 0 := by linarith
      have hu1 : u = 1 := by linarith
      have he : x = a := by simpa [hv0,hw0,hu1] using hx.symm
      rw [he, convexJoin_singleton_left, mem_iUnion]
      exact ⟨b, mem_iUnion.mpr ⟨left_mem_segment ℝ b c, left_mem_segment ℝ a b⟩⟩
    · let t := v + w
      let y := (v/t) • b + (w/t) • c
      have ht : 0 < t := h
      have hst : v/t+w/t=1 := by rw [← add_div, div_self ht.ne']
      have hy : y ∈ segment ℝ b c :=
        ⟨_,_,div_nonneg hv ht.le,div_nonneg hw ht.le,hst,rfl⟩
      rw [convexJoin_singleton_left, mem_iUnion]
      refine ⟨y, mem_iUnion.mpr ⟨hy, ⟨u,t,hu,ht.le,?_,?_⟩⟩⟩
      · dsimp [t]
        linarith
      · dsimp [y]
        rw [smul_add, smul_smul, smul_smul, mul_div_cancel₀ _ ht.ne',
          mul_div_cancel₀ _ ht.ne', ← add_assoc]
        exact hx

theorem inTriangle_iff_oriented_sides (a b c x : CTPoint)
    (h : ctDet a b c ≠ 0) :
    x ∈ convexHull ℝ ({a,b,c} : Set CTPoint) ↔
      0 ≤ ctDet b c x / ctDet a b c ∧
      0 ≤ ctDet c a x / ctDet a b c ∧
      0 ≤ ctDet a b x / ctDet a b c := by
  rw [inTriangle_iff_barycentric]
  constructor
  · rintro ⟨u,v,w,hu,hv,hw,hs,hx⟩
    obtain ⟨h₁,h₂,h₃⟩ := det_barycentric a b c x u v w hs hx
    rw [h₁,h₂,h₃, mul_div_cancel_right₀ _ h,
      mul_div_cancel_right₀ _ h, mul_div_cancel_right₀ _ h]
    exact ⟨hu,hv,hw⟩
  · rintro ⟨hu,hv,hw⟩
    refine ⟨_,_,_,hu,hv,hw,?_,reconstructed_coordinates a b c x h⟩
    rw [← add_div, ← add_div, sum_det, div_self h]

end CompatibleTriangulations
