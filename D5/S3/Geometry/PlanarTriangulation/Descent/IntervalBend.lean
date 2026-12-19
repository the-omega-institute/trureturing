/- GID: D5/S3/Geometry/PlanarTriangulation/Descent/IntervalBend
   generality: G
   mirror-B: none(waiver:internal-detail)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Internal interval bend lemmas for the planar triangulation proof. -/

import D5.S3.Geometry.PlanarTriangulation.Descent.MeshHeight

namespace D5.S3.Geometry.PlanarTriangulation

open Set

private theorem interval_cell_from_left {ι : Type*} [Finite ι] (J : ι → Set ℝ)
    (hclosed : ∀ i, IsClosed (J i))
    (hcover : Icc 0 1 ⊆ ⋃ i, J i) {t : ℝ} (ht : t ∈ Ioc 0 1) :
    ∃ i, t ∈ J i ∧ ∃ s ∈ J i, s < t := by
  let L := {i // ∃ s ∈ J i, s < t}
  have hc : IsClosed (⋃ i : L, J i.val) := isClosed_iUnion_of_finite fun i => hclosed i.val
  have hs : Ioo 0 t ⊆ ⋃ i : L, J i.val := by
    intro s hs
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover ⟨hs.1.le,hs.2.le.trans ht.2⟩)
    exact mem_iUnion.mpr ⟨⟨i,s,hi,hs.2⟩,hi⟩
  have hmem : t ∈ closure (Ioo 0 t) := by
    rw [closure_Ioo ht.1.ne]
    exact ⟨ht.1.le,le_rfl⟩
  obtain ⟨i,hi⟩ := mem_iUnion.mp (closure_minimal hs hc hmem)
  exact ⟨i,hi,i.property⟩

/-- A continuous piecewise-affine graph on a finitely covered interval must
    have a downward bend if its final value falls below the initial affine piece. -/
theorem downward_bend_of_not_supported {ι : Type*} [Finite ι]
    (J : ι → Set ℝ) (m b : ι → ℝ) (f : ℝ → ℝ)
    (hcompact : ∀ i, IsCompact (J i))
    (hconvex : ∀ i, Convex ℝ (J i)) (hsub : ∀ i, J i ⊆ Icc 0 1)
    (hcover : Icc 0 1 ⊆ ⋃ i, J i) (hval : ∀ i t, t ∈ J i → f t = m i * t + b i)
    (start : ι) {δ : ℝ} (hδ : 0 < δ) (hstart : Icc 0 δ ⊆ J start)
    (hend : f 1 < m start + b start) :
    ∃ i j t s r, t ∈ J i ∧ t ∈ J j ∧ s ∈ J i ∧ r ∈ J j ∧
      s < t ∧ t < r ∧ m j < m i := by
  classical
  let g (t : ℝ) := f t - (m start * t + b start)
  have hgval (i) (t) (ht : t ∈ J i) :
      g t = (m i - m start) * t + (b i - b start) := by
    dsimp [g]
    rw [hval i t ht]
    ring
  have hg0 : g 0 = 0 := by
    dsimp [g]
    rw [hval start 0 (hstart ⟨le_rfl,hδ.le⟩),sub_self]
  have hg1 : g 1 < 0 := by simp only [g,mul_one,sub_neg]; exact hend
  have hgcont : ContinuousOn g (Icc 0 1) := by
    have hEq : (⋃ i, J i) = Icc 0 1 :=
      Subset.antisymm (iUnion_subset hsub) hcover
    rw [← hEq]
    apply (locallyFinite_of_finite J).continuousOn_iUnion
    · exact fun i => (hcompact i).isClosed
    · intro i
      have hc : Continuous (fun t : ℝ => (m i - m start) * t + (b i - b start)) :=
        (continuous_const.mul continuous_id).add continuous_const
      exact hc.continuousOn.congr (fun t ht => hgval i t ht)
  obtain ⟨v,hv,hmin⟩ := isCompact_Icc.exists_isMinOn
    ⟨0,le_rfl,zero_le_one⟩ hgcont
  have hvneg : g v < 0 := (hmin (show (1 : ℝ) ∈ Icc 0 1 from ⟨zero_le_one,le_rfl⟩)).trans_lt hg1
  have hcompactMin : IsCompact (Icc 0 1 ∩ {t | g t = g v}) :=
    by
      have he : Icc 0 1 ∩ {t | g t = g v} =
          ⋃ i, J i ∩ {t | (m i - m start) * t + (b i - b start) = g v} := by
        ext t
        constructor
        · rintro ⟨ht,he⟩
          obtain ⟨i,hi⟩ := mem_iUnion.mp (hcover ht)
          exact mem_iUnion.mpr ⟨i,hi,(hgval i t hi).symm.trans he⟩
        · intro ht
          obtain ⟨i,hi,he⟩ := mem_iUnion.mp ht
          exact ⟨hsub i hi,(hgval i t hi).trans he⟩
      rw [he]
      apply isCompact_iUnion
      intro i
      exact (hcompact i).inter_right (isClosed_eq
        ((continuous_const.mul continuous_id).add continuous_const) continuous_const)
  obtain ⟨u,hu,humin⟩ := hcompactMin.exists_isMinOn
    ⟨v,hv,rfl⟩ (continuousOn_id (s := Icc 0 1 ∩ {t | g t = g v}))
  have hu0 : 0 < u := by
    refine lt_of_le_of_ne hu.1.1 ?_
    intro he
    have he' : g u = g v := hu.2
    rw [← he,hg0] at he'
    exact hvneg.ne he'.symm
  obtain ⟨i,hi,w,hw,hwlt⟩ := interval_cell_from_left J
    (fun i => (hcompact i).isClosed) hcover ⟨hu0,hu.1.2⟩
  have hgu : g u < g w := by
    refine lt_of_le_of_ne (hu.2.symm ▸ hmin (hsub i hw)) ?_
    intro he
    have hwmin : w ∈ Icc 0 1 ∩ {t | g t = g v} := ⟨hsub i hw,he.symm.trans hu.2⟩
    exact hwlt.not_ge (humin hwmin)
  have hnegative (i : ι) {x y : ℝ} (hx : x ∈ J i) (hy : y ∈ J i)
      (hlt : x < y) (hglt : g y < g x) : m i < m start := by
    rw [hgval i x hx,hgval i y hy] at hglt
    by_contra! h
    nlinarith only [hglt,mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hlt.le)]
  let N := {i // m i < m start ∧ ∃ x ∈ J i, ∃ y ∈ J i, x < y}
  let S := ⋃ j : N, J j.val
  have hSn : S.Nonempty := ⟨u,mem_iUnion.mpr ⟨⟨i,hnegative i hw hi hwlt hgu,w,hw,u,hi,hwlt⟩,hi⟩⟩
  have hSc : IsCompact S := isCompact_iUnion fun i : N => hcompact i.val
  obtain ⟨t,ht,htmin⟩ := hSc.exists_isMinOn hSn continuousOn_id
  obtain ⟨j,hjt⟩ := mem_iUnion.mp ht
  obtain ⟨x,hx,y,hy,hxy⟩ := j.property.2
  have htx : t ≤ x := htmin (mem_iUnion.mpr ⟨j,hx⟩)
  have hty : t < y := htx.trans_lt hxy
  have htpos : 0 < t := by
    refine lt_of_le_of_ne (hsub j.val hjt).1 ?_
    intro he
    have hd : 0 < min y δ := lt_min (he ▸ hty) hδ
    obtain ⟨r,hr0,hr⟩ := exists_between hd
    have hrs : r ∈ J start := hstart ⟨hr0.le,(hr.trans_le (min_le_right _ _)).le⟩
    have hrj : r ∈ J j.val := (hconvex j.val).segment_subset hjt hy
      (by rw [segment_eq_Icc (hty.le),← he]; exact ⟨hr0.le,(hr.trans_le (min_le_left _ _)).le⟩)
    have hgj := hgval j.val r hrj
    have hgjs := hgval j.val t hjt
    rw [← he, hg0, mul_zero, zero_add] at hgjs
    have hgz : g r = 0 := by dsimp [g]; rw [hval start r hrs,sub_self]
    rw [hgz,← hgjs,add_zero] at hgj
    exact (mul_neg_of_neg_of_pos (sub_neg.mpr j.property.1) hr0).ne hgj.symm
  obtain ⟨k,hkt,z,hkz,hzt⟩ := interval_cell_from_left J
    (fun i => (hcompact i).isClosed) hcover ⟨htpos,(hsub j.val hjt).2⟩
  have hkle : m start ≤ m k := by
    by_contra! hk
    have hz : z ∈ S := mem_iUnion.mpr ⟨⟨k,hk,z,hkz,t,hkt,hzt⟩,hkz⟩
    exact hzt.not_ge (htmin hz)
  exact ⟨k,j,t,z,y,hkt,hjt,hkz,hy,hzt,hty,j.property.1.trans_le hkle⟩

end D5.S3.Geometry.PlanarTriangulation
