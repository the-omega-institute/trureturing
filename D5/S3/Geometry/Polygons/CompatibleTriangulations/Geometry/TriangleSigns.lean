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


private theorem div_nonneg_of_determinant_signs {a b c d : ℝ}
    (hb : b ≠ 0) (hd : d ≠ 0)
    (hac : (0 < a ↔ 0 < c)) (hac' : (a = 0 ↔ c = 0))
    (hbd : (0 < b ↔ 0 < d)) :
    0 ≤ a / b ↔ 0 ≤ c / d := by
  have ha : 0 ≤ a ↔ 0 ≤ c := by
    rw [le_iff_lt_or_eq, le_iff_lt_or_eq]
    simpa only [eq_comm (a := (0 : ℝ))] using or_congr hac hac'
  have ha' : a ≤ 0 ↔ c ≤ 0 := by
    simp only [← not_lt]
    exact not_congr hac
  rcases lt_or_gt_of_ne hb with hh | hh
  · have hd' : d < 0 := lt_of_le_of_ne (le_of_not_gt (fun h => hh.not_gt (hbd.mpr h))) hd
    simp only [le_div_iff_of_neg hh, le_div_iff_of_neg hd', zero_mul]
    exact ha'
  · simp only [le_div_iff₀ hh, le_div_iff₀ (hbd.mp hh), zero_mul]
    exact ha

private theorem det_zero_iff_of_signs {a b : ℝ}
    (h₁ : (0 < a ↔ 0 < b)) (h₂ : (a < 0 ↔ b < 0)) :
    a = 0 ↔ b = 0 := by
  have characterise (x : ℝ) : x = 0 ↔ ¬ 0 < x ∧ ¬ x < 0 := by
    constructor
    · rintro rfl
      exact ⟨lt_irrefl _, lt_irrefl _⟩
    · rintro ⟨hpos, hneg⟩
      exact le_antisymm (le_of_not_gt hpos) (le_of_not_gt hneg)
  rw [characterise a, characterise b]
  exact and_congr (not_congr h₁) (not_congr h₂)

theorem labelled_triangle_membership_of_same_order_type {I : Type} (p q : I → CTPoint)
    (hs : ∀ a b c, (0 < ctDet (p a) (p b) (p c) ↔ 0 < ctDet (q a) (q b) (q c)) ∧
      (ctDet (p a) (p b) (p c) < 0 ↔ ctDet (q a) (q b) (q c) < 0))
    {a b c : I} (hn : ctDet (p a) (p b) (p c) ≠ 0) (d : I) :
    p d ∈ ctArea p {a,b,c} ↔ q d ∈ ctArea q {a,b,c} := by
  have hz x y z := det_zero_iff_of_signs (hs x y z).1 (hs x y z).2
  have hq : ctDet (q a) (q b) (q c) ≠ 0 := fun h => hn ((hz a b c).mpr h)
  have he (f : I → CTPoint) :
      ctArea f {a,b,c} = convexHull ℝ ({f a,f b,f c} : Set CTPoint) := by
    rw [ctArea]
    simp only [image_insert_eq, image_singleton]
  rw [he p, he q, inTriangle_iff_oriented_sides _ _ _ _ hn,
      inTriangle_iff_oriented_sides _ _ _ _ hq]
  exact and_congr (div_nonneg_of_determinant_signs hn hq (hs b c d).1
    (hz b c d) (hs a b c).1) (and_congr
    (div_nonneg_of_determinant_signs hn hq (hs c a d).1 (hz c a d) (hs a b c).1)
    (div_nonneg_of_determinant_signs hn hq (hs a b d).1 (hz a b d) (hs a b c).1))

end CompatibleTriangulations
