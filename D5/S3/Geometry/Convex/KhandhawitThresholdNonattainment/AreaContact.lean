/- GID: D5/S3/Geometry/Convex/KhandhawitThresholdNonattainment/AreaContact
   generality: G
   mirror-B: D5/B/S3/Geometry/Convex/KhandhawitThresholdNonattainment/AreaContact
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Equality of the weighted-width area bound forces projection widths and supporting contacts. -/

import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Basis.Fin
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Tactic

namespace D5.S3.Geometry.Convex.KhandhawitThresholdNonattainment

noncomputable section

namespace AreaContact

open Set MeasureTheory MeasureTheory.Measure
open scoped Pointwise ENNReal Matrix

private abbrev Plane := ℝ × ℝ

def area (K : Set Plane) : ℝ := (volume : Measure Plane).real K

def box (r t a b : ℝ) : Set Plane :=
  Icc r (r+a) ×ˢ Icc t (t+b)

def form (α β : ℝ) (p : Plane) : ℝ := α * p.1 + β * p.2

def HasWidth (K : Set Plane) (f : Plane → ℝ) (w : ℝ) : Prop :=
  IsGreatest {v | ∃ p ∈ K, ∃ p' ∈ K, v = f p - f p'} w

def ExposesEdge (K : Set Plane) (α β m : ℝ) : Prop :=
  (α ≠ 0 ∨ β ≠ 0) ∧
    (∀ p ∈ K, m ≤ form α β p) ∧
    (∃ p ∈ K, m < form α β p) ∧
    ∃ p ∈ K, ∃ q ∈ K, p ≠ q ∧ form α β p = m ∧ form α β q = m

private def projectionLength (f : Plane → ℝ) (K : Set Plane) : ℝ :=
  (volume : Measure ℝ).real (f '' K)

private theorem box_compact (r t a b : ℝ) : IsCompact (box r t a b) :=
  isCompact_Icc.prod isCompact_Icc

private theorem box_nonempty {r t a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (box r t a b).Nonempty :=
  ⟨(r,t), ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩⟩

private theorem area_box {r t a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    area (box r t a b) = a * b := by
  rw [area, measureReal_def, box, Measure.volume_eq_prod, Measure.prod_prod,
    Real.volume_Icc, Real.volume_Icc]
  rw [show r + a - r = a by ring, show t + b - t = b by ring,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb]

private theorem compact_convex_interval {S : Set ℝ} (hc : IsCompact S)
    (hv : Convex ℝ S) (hn : S.Nonempty) :
    ∃ l u : ℝ, l ≤ u ∧ S = Icc l u := by
  have he := eq_Icc_of_connected_compact (hv.isConnected hn) hc
  obtain ⟨p,hp⟩ := hn
  have hp' : p ∈ Icc (sInf S) (sSup S) := he ▸ hp
  exact ⟨sInf S, sSup S, hp'.1.trans hp'.2, he⟩

private theorem interval_add {l u v w : ℝ} (hlu : l ≤ u) (hvw : v ≤ w) :
    Icc l u + Icc v w = Icc (l+v) (u+w) := by
  ext z
  constructor
  · rintro ⟨x,hx,y,hy,rfl⟩
    exact ⟨add_le_add hx.1 hy.1, add_le_add hx.2 hy.2⟩
  · intro hz
    let x := min u (z-v)
    have hx : x ∈ Icc l u :=
      ⟨le_min hlu (by linarith [hz.1]), min_le_left _ _⟩
    have hy : z-x ∈ Icc v w := by
      constructor
      · have := min_le_right u (z-v)
        dsimp [x]
        linarith
      · dsimp [x]
        by_cases h : u ≤ z-v
        · rw [min_eq_left h]
          linarith [hz.2]
        · rw [min_eq_right (le_of_not_ge h)]
          linarith
    exact ⟨x,hx,z-x,hy,by ring⟩

private theorem interval_grow_measure {S : Set ℝ} (hc : IsCompact S)
    (hv : Convex ℝ S) (hn : S.Nonempty) {l u : ℝ} (hlu : l ≤ u) :
    volume (S + Icc l u) = volume S + ENNReal.ofReal (u-l) := by
  obtain ⟨v,w,hvw,rfl⟩ := compact_convex_interval hc hv hn
  rw [interval_add hvw hlu, Real.volume_Icc, Real.volume_Icc,
    ← ENNReal.ofReal_add (sub_nonneg.mpr hvw) (sub_nonneg.mpr hlu)]
  congr 1
  ring

private theorem width_of_projection {K : Set Plane} (hK : IsCompact K)
    (hv : Convex ℝ K) (hn : K.Nonempty) (f : Plane →ₗ[ℝ] ℝ) :
    HasWidth K f (projectionLength f K) := by
  obtain ⟨l,u,hlu,he⟩ := compact_convex_interval
    (hK.image f.continuous_of_finiteDimensional) (hv.linear_image f) (hn.image f)
  have hlen : projectionLength f K = u-l := by
    rw [projectionLength, he, measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (sub_nonneg.mpr hlu)]
  have hl : l ∈ f '' K := by rw [he]; exact ⟨le_rfl,hlu⟩
  have hu : u ∈ f '' K := by rw [he]; exact ⟨hlu,le_rfl⟩
  obtain ⟨p,hp,hp'⟩ := hu
  obtain ⟨q,hq,hq'⟩ := hl
  refine ⟨⟨p,hp,q,hq,by rw [hlen,hp',hq']⟩, ?_⟩
  rintro _ ⟨x,hx,y,hy,rfl⟩
  have hx' : f x ∈ Icc l u := he ▸ mem_image_of_mem f hx
  have hy' : f y ∈ Icc l u := he ▸ mem_image_of_mem f hy
  rw [hlen]
  exact sub_le_sub hx'.2 hy'.1

private def growY (K : Set Plane) (l u : ℝ) : Set Plane := K + ({0} ×ˢ Icc l u)
private def growX (K : Set Plane) (l u : ℝ) : Set Plane := K + (Icc l u ×ˢ {0})

private theorem growY_compact {K : Set Plane} (hK : IsCompact K) (l u : ℝ) :
    IsCompact (growY K l u) :=
  hK.add (isCompact_singleton.prod isCompact_Icc)

private theorem growY_convex {K : Set Plane} (hK : Convex ℝ K) (l u : ℝ) :
    Convex ℝ (growY K l u) :=
  hK.add ((convex_singleton (0 : ℝ)).prod (convex_Icc l u))

private theorem sliceY_grow (K : Set Plane) (x l u : ℝ) :
    Prod.mk x ⁻¹' growY K l u = (Prod.mk x ⁻¹' K) + Icc l u := by
  ext y
  change (x,y) ∈ K + ({0} ×ˢ Icc l u) ↔
    y ∈ (Prod.mk x ⁻¹' K) + Icc l u
  constructor
  · rintro ⟨p,hp,q,hq,he⟩
    have hq0 : q.1 = 0 := hq.1
    have hx : p.1 = x := by
      have h := congrArg Prod.fst he
      change p.1 + q.1 = x at h
      linarith
    refine ⟨p.2, ?_, q.2, hq.2, congrArg Prod.snd he⟩
    change (x,p.2) ∈ K
    rw [← hx]
    exact hp
  · rintro ⟨v,hv,w,hw,rfl⟩
    exact ⟨(x,v),hv,(0,w),⟨rfl,hw⟩,by simp⟩

private theorem sliceY_compact {K : Set Plane} (hK : IsCompact K) (x : ℝ) :
    IsCompact (Prod.mk x ⁻¹' K) := by
  apply (hK.image continuous_snd).of_isClosed_subset
    (hK.isClosed.preimage (by fun_prop))
  intro y hy
  exact ⟨(x,y),hy,rfl⟩

private theorem sliceY_convex {K : Set Plane} (hK : Convex ℝ K) (x : ℝ) :
    Convex ℝ (Prod.mk x ⁻¹' K) := by
  intro y hy z hz a b ha hb hab
  change (x,a*y+b*z) ∈ K
  have hy' : (x,y) ∈ K := hy
  have hz' : (x,z) ∈ K := hz
  have h := hK hy' hz' ha hb hab
  change (a*x+b*x,a*y+b*z) ∈ K at h
  rwa [show a*x+b*x = x by rw [← add_mul, hab, one_mul]] at h

private theorem sliceY_nonempty_iff (K : Set Plane) (x : ℝ) :
    (Prod.mk x ⁻¹' K).Nonempty ↔ x ∈ Prod.fst '' K := by
  constructor
  · rintro ⟨y,hy⟩
    exact ⟨(x,y),hy,rfl⟩
  · rintro ⟨⟨x',y⟩,hy,h⟩
    change x' = x at h
    subst x'
    exact ⟨y,hy⟩

/-- Fubini gives the exact area of a vertical segment expansion. -/
private theorem area_growY {K : Set Plane} (hK : IsCompact K) (hv : Convex ℝ K)
    {l u : ℝ} (hlu : l ≤ u) :
    area (growY K l u) = area K + (u-l) * projectionLength Prod.fst K := by
  classical
  let X := Prod.fst '' K
  let F : ℝ → ℝ≥0∞ := fun x => volume (Prod.mk x ⁻¹' K)
  have hX : IsCompact X := hK.image continuous_fst
  have hslice (x : ℝ) :
      volume (Prod.mk x ⁻¹' growY K l u) =
        F x + X.indicator (fun _ => ENNReal.ofReal (u-l)) x := by
    rw [sliceY_grow]
    by_cases hx : x ∈ X
    · rw [indicator_of_mem hx]
      exact interval_grow_measure (sliceY_compact hK x) (sliceY_convex hv x)
        ((sliceY_nonempty_iff K x).mpr hx) hlu
    · rw [indicator_of_notMem hx]
      have hE : Prod.mk x ⁻¹' K = ∅ :=
        not_nonempty_iff_eq_empty.mp (fun h => hx ((sliceY_nonempty_iff K x).mp h))
      simp [F,hE]
  have hF : Measurable F := measurable_measure_prodMk_left hK.isClosed.measurableSet
  have hvol : volume (growY K l u) =
      volume K + ENNReal.ofReal (u-l) * volume X := calc
    volume (growY K l u) =
        ∫⁻ x : ℝ, volume (Prod.mk x ⁻¹' growY K l u) :=
      Measure.prod_apply (growY_compact hK l u).isClosed.measurableSet
    _ = ∫⁻ x : ℝ, F x + X.indicator (fun _ => ENNReal.ofReal (u-l)) x :=
      lintegral_congr hslice
    _ = (∫⁻ x : ℝ, F x) + ENNReal.ofReal (u-l) * volume X := by
      rw [lintegral_add_left hF, lintegral_indicator_const hX.isClosed.measurableSet]
    _ = _ := by
      rw [← Measure.prod_apply hK.isClosed.measurableSet, ← Measure.volume_eq_prod ℝ ℝ]
  rw [area, area, projectionLength, measureReal_def, measureReal_def, measureReal_def,
    hvol, ENNReal.toReal_add hK.measure_lt_top.ne
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hX.measure_lt_top.ne),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.mpr hlu)]

private theorem area_swap (K : Set Plane) (hK : IsCompact K) :
    area (Prod.swap '' K) = area K := by
  rw [area, area, image_swap_eq_preimage_swap]
  exact (Measure.measurePreserving_swap (μ := (volume : Measure ℝ))
    (ν := (volume : Measure ℝ))).measureReal_preimage hK.isClosed.measurableSet.nullMeasurableSet

private theorem swap_growX (K : Set Plane) (l u : ℝ) :
    Prod.swap '' growX K l u = growY (Prod.swap '' K) l u := by
  ext p
  constructor
  · rintro ⟨_,⟨v,hv,w,hw,rfl⟩,rfl⟩
    exact ⟨v.swap,⟨v,hv,rfl⟩,w.swap,⟨hw.2,hw.1⟩,rfl⟩
  · rintro ⟨_,⟨v,hv,rfl⟩,w,hw,rfl⟩
    exact ⟨v+w.swap,⟨v,hv,w.swap,⟨hw.2,hw.1⟩,rfl⟩,by simp⟩

private theorem area_growX {K : Set Plane} (hK : IsCompact K) (hv : Convex ℝ K)
    {l u : ℝ} (hlu : l ≤ u) :
    area (growX K l u) = area K + (u-l) * projectionLength Prod.snd K := by
  have hc : IsCompact (growX K l u) :=
    hK.add (isCompact_Icc.prod isCompact_singleton)
  rw [← area_swap _ hc, swap_growX]
  rw [area_growY (hK.image continuous_swap)
    (hv.linear_image (LinearEquiv.prodComm ℝ ℝ ℝ).toLinearMap) hlu, area_swap _ hK]
  have hproj : Prod.fst '' (Prod.swap '' K) = Prod.snd '' K := by
    rw [image_image]
    rfl
  simp only [projectionLength,hproj]

private theorem projection_growY (K : Set Plane) (l u : ℝ) :
    Prod.snd '' growY K l u = (Prod.snd '' K) + Icc l u := by
  ext y
  constructor
  · rintro ⟨_,⟨p,hp,q,hq,rfl⟩,rfl⟩
    exact ⟨p.2,⟨p,hp,rfl⟩,q.2,hq.2,rfl⟩
  · rintro ⟨_,⟨p,hp,rfl⟩,w,hw,rfl⟩
    exact ⟨p+(0,w),⟨p,hp,(0,w),⟨rfl,hw⟩,rfl⟩,rfl⟩

private theorem box_eq_sum (r t a b : ℝ) :
    box r t a b = ({0} ×ˢ Icc t (t+b)) + (Icc r (r+a) ×ˢ {0}) := by
  ext p
  constructor
  · intro hp
    exact ⟨(0,p.2),⟨rfl,hp.2⟩,(p.1,0),⟨hp.1,rfl⟩,by simp⟩
  · rintro ⟨v,hv,w,hw,rfl⟩
    have hv0 : v.1 = 0 := hv.1
    have hw0 : w.2 = 0 := hw.2
    change v.1+w.1 ∈ Icc r (r+a) ∧ v.2+w.2 ∈ Icc t (t+b)
    simpa [hv0,hw0] using And.intro hw.1 hv.2

/-- Exact polynomial for addition of an arbitrary translate of a box. -/
private theorem area_add_box {K : Set Plane} (hK : IsCompact K) (hv : Convex ℝ K)
    (hn : K.Nonempty) {r t a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    area (K + box r t a b) =
      area K + a * projectionLength Prod.snd K +
        b * projectionLength Prod.fst K + a*b := by
  rw [box_eq_sum, ← add_assoc]
  change area (growX (growY K t (t+b)) r (r+a)) = _
  rw [area_growX (growY_compact hK _ _) (growY_convex hv _ _) (by linarith),
    area_growY hK hv (by linarith)]
  have hy : projectionLength Prod.snd (growY K t (t+b)) =
      projectionLength Prod.snd K + b := by
    have hc := hK.image continuous_snd
    have h := interval_grow_measure hc
      (hv.linear_image (LinearMap.snd ℝ ℝ ℝ)) (hn.image Prod.snd)
      (show t ≤ t+b by linarith)
    rw [projectionLength, projection_growY, measureReal_def, h, ENNReal.toReal_add
      hc.measure_lt_top.ne ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by linarith)]
    rw [projectionLength, measureReal_def]
    ring
  rw [hy]
  ring

private theorem smul_box {r t a b ε : ℝ} (hε : 0 < ε) :
    ε • box r t a b = box (ε*r) (ε*t) (ε*a) (ε*b) := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    change (r ≤ q.1 ∧ q.1 ≤ r+a) ∧ (t ≤ q.2 ∧ q.2 ≤ t+b) at hq
    change (ε*r ≤ ε*q.1 ∧ ε*q.1 ≤ ε*r+ε*a) ∧
      (ε*t ≤ ε*q.2 ∧ ε*q.2 ≤ ε*t+ε*b)
    refine ⟨⟨mul_le_mul_of_nonneg_left hq.1.1 hε.le, ?_⟩,
      ⟨mul_le_mul_of_nonneg_left hq.2.1 hε.le, ?_⟩⟩
    · rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hq.1.2 hε.le
    · rw [← mul_add]
      exact mul_le_mul_of_nonneg_left hq.2.2 hε.le
  · intro hp
    change (ε*r ≤ p.1 ∧ p.1 ≤ ε*r+ε*a) ∧
      (ε*t ≤ p.2 ∧ p.2 ≤ ε*t+ε*b) at hp
    refine ⟨(p.1/ε,p.2/ε), ?_, ?_⟩
    · change (r ≤ p.1/ε ∧ p.1/ε ≤ r+a) ∧
        (t ≤ p.2/ε ∧ p.2/ε ≤ t+b)
      refine ⟨⟨(le_div_iff₀ hε).2 ?_, (div_le_iff₀ hε).2 ?_⟩,
        ⟨(le_div_iff₀ hε).2 ?_, (div_le_iff₀ hε).2 ?_⟩⟩
      · simpa [mul_comm] using hp.1.1
      · nlinarith only [hp.1.2]
      · simpa [mul_comm] using hp.2.1
      · nlinarith only [hp.2.2]
    · apply Prod.ext <;> change ε * (_ / ε) = _ <;> field_simp

private theorem area_scale {K : Set Plane} {ε : ℝ} (hε : 0 ≤ ε) :
    area (ε • K) = ε^2 * area K := by
  letI : Measure.IsAddHaarMeasure (volume : Measure Plane) :=
    Measure.prod.instIsAddHaarMeasure _ _
  rw [area, area, measureReal_def, measureReal_def,
    addHaar_smul_of_nonneg volume hε, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hε _)]
  simp [Module.finrank_prod]

private theorem expanded_subset {K R : Set Plane} (hv : Convex ℝ K)
    (hR : R ⊆ K) {ε : ℝ} (hε : 0 ≤ ε) :
    K + ε • R ⊆ (1+ε) • K := by
  rw [hv.add_smul (by norm_num : (0:ℝ) ≤ 1) hε, one_smul]
  exact add_subset_add Subset.rfl (smul_set_mono hR)

private theorem area_expanded {K : Set Plane} (hK : IsCompact K) (hv : Convex ℝ K)
    (hn : K.Nonempty) {r t a b ε : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hε : 0 < ε) :
    area (K + ε • box r t a b) =
      area K + ε * (a * projectionLength Prod.snd K +
        b * projectionLength Prod.fst K) + ε^2 * (a*b) := by
  rw [smul_box hε, area_add_box hK hv hn (mul_nonneg hε.le ha) (mul_nonneg hε.le hb)]
  ring

/-- Linear coefficient comparison, via one explicitly chosen positive epsilon. -/
private theorem linear_coefficient {X Y : ℝ} (h : ∀ ε : ℝ, 0 < ε → X ≤ ε*Y) :
    X ≤ 0 := by
  by_contra! hX
  obtain ⟨ε,hε,hlt⟩ := exists_pos_mul_lt hX Y
  exact (not_lt_of_ge (h ε hε)) (by simpa [mul_comm] using hlt)

private theorem weighted_width_bound {K : Set Plane} (hK : IsCompact K) (hv : Convex ℝ K)
    {r t a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : box r t a b ⊆ K) :
    a * projectionLength Prod.snd K + b * projectionLength Prod.fst K ≤ 2 * area K := by
  have hn := (box_nonempty (r := r) (t := t) ha hb).mono hR
  apply sub_nonpos.mp
  apply linear_coefficient (Y := area K-a*b)
  intro ε hε
  have hle := measureReal_mono (μ := (volume : Measure Plane))
    (expanded_subset hv hR hε.le) (IsCompact.smul (1+ε) hK).measure_lt_top.ne
  change area (K + ε • box r t a b) ≤ area ((1+ε) • K) at hle
  rw [area_expanded hK hv hn ha hb hε, area_scale (by linarith : 0 ≤ 1+ε)] at hle
  apply (mul_le_mul_iff_right₀ hε).mp
  nlinarith only [hle]

/-- Area of a parallelogram parameterized by a box, with no independence assumption. -/
private theorem affine_box_area (p v w : Plane) {h : ℝ} (hh : 0 ≤ h) :
    area ((fun x : Plane => p + x.1 • v + x.2 • w) '' box 0 0 1 h) =
      |v.1*w.2-v.2*w.1| * h := by
  let M : Matrix (Fin 2) (Fin 2) ℝ := !![v.1,w.1;v.2,w.2]
  let F := M.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ)
  have hF (x : Plane) : F x = x.1 • v + x.2 • w := by
    rw [show F = M.toLin (Module.Basis.finTwoProd ℝ) (Module.Basis.finTwoProd ℝ) from rfl,
      Matrix.toLin_apply]
    apply Prod.ext <;>
      simp [M, Fin.sum_univ_two, Matrix.mulVec, dotProduct, mul_add] <;> ring
  have hset :
      (fun x : Plane => p + x.1 • v + x.2 • w) '' box 0 0 1 h =
        (fun x : Plane => p+x) '' (F '' box 0 0 1 h) := by
    rw [image_image]
    apply congrArg (fun f : Plane → Plane => f '' box 0 0 1 h)
    funext x
    simp [hF, add_assoc]
  letI : Measure.IsAddHaarMeasure (volume : Measure Plane) :=
    Measure.prod.instIsAddHaarMeasure _ _
  rw [hset, area, measureReal_def, image_add_left, measure_preimage_add,
    addHaar_image_linearMap, show LinearMap.det F = M.det by exact LinearMap.det_toLin _ _,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _)]
  change |M.det| * area (box 0 0 1 h) = _
  rw [area_box (by norm_num : (0:ℝ) ≤ 1) hh, Matrix.det_fin_two]
  simp [M, mul_comm]

/-- A nonzero supporting segment and a strictly interior-side point determine
    a nonzero parallelogram determinant. -/
private theorem edge_det_ne_zero {α β m : ℝ} {p q z : Plane}
    (hpq : p ≠ q) (hp : form α β p = m) (hq : form α β q = m)
    (hz : m < form α β z) :
    (q.1-p.1)*(z.2-p.2) - (q.2-p.2)*(z.1-p.1) ≠ 0 := by
  intro hd
  have he : α*(q.1-p.1)+β*(q.2-p.2) = 0 := by
    unfold form at hp hq
    linarith
  have hg : 0 < α*(z.1-p.1)+β*(z.2-p.2) := by
    unfold form at hp hz
    linarith
  have hx : (q.1-p.1)*(α*(z.1-p.1)+β*(z.2-p.2)) = 0 := by
    linear_combination (z.1-p.1)*he + β*hd
  have hy : (q.2-p.2)*(α*(z.1-p.1)+β*(z.2-p.2)) = 0 := by
    linear_combination (z.2-p.2)*he - α*hd
  apply hpq
  exact Prod.ext (by linarith [(mul_eq_zero.mp hx).resolve_right hg.ne'])
    (by linarith [(mul_eq_zero.mp hy).resolve_right hg.ne'])

private theorem form_add (α β : ℝ) (p q : Plane) :
    form α β (p + q) = form α β p + form α β q := by
  unfold form
  change α*(p.1+q.1)+β*(p.2+q.2) = _
  ring

private theorem form_smul (α β ε : ℝ) (p : Plane) :
    form α β (ε • p) = ε * form α β p := by
  unfold form
  change α*(ε*p.1)+β*(ε*p.2) = _
  ring

/-- Equality forces contact on any proper supporting line containing a segment.
    The missing strip has area bounded below linearly in epsilon. -/
private theorem contact_of_weighted_width_eq {K : Set Plane} (hK : IsCompact K)
    (hv : Convex ℝ K) {r t a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hR : box r t a b ⊆ K)
    (heq : 2 * area K =
      a * projectionLength Prod.snd K + b * projectionLength Prod.fst K)
    {α β m : ℝ} (he : ExposesEdge K α β m) :
    ∃ p ∈ box r t a b, form α β p = m := by
  by_contra! hno
  let R := box r t a b
  have hRc : IsCompact R := box_compact _ _ _ _
  have hRn : R.Nonempty := box_nonempty ha hb
  have hstrict (x : Plane) (hx : x ∈ R) : m < form α β x :=
    lt_of_le_of_ne (he.2.1 x (hR hx)) (Ne.symm (hno x hx))
  have hfc : Continuous (form α β) := by
    unfold form
    fun_prop
  obtain ⟨m',hm',hm'b⟩ := hRc.exists_forall_le' hfc.continuousOn hstrict
  obtain ⟨z,hz,hz'⟩ := he.2.2.1
  obtain ⟨p,hp,q,hq,hpq,hpm,hqm⟩ := he.2.2.2
  let γ := m'-m
  let D := form α β z - m
  have hγ : 0 < γ := sub_pos.mpr hm'
  have hD : 0 < D := sub_pos.mpr hz'
  obtain ⟨η₀,hη₀,hη₀b⟩ := exists_pos_mul_lt hγ D
  let η := min η₀ 1
  have hη : 0 < η := lt_min hη₀ zero_lt_one
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηγ : η*D < γ :=
    (mul_le_mul_of_nonneg_right (min_le_left η₀ 1) hD.le).trans_lt
      (by simpa [mul_comm] using hη₀b)
  let V := q-p
  let W := z-p
  let C := |V.1*W.2-V.2*W.1| * η
  have hC : 0 < C := mul_pos (abs_pos.mpr (edge_det_ne_zero hpq hpm hqm hz')) hη
  have hn := hRn.mono hR
  have hlin (ε : ℝ) (hε : 0 < ε) : C ≤ ε*(area K-a*b) := by
    let B := K + ε • R
    let U := (fun x : Plane => (1+ε) • p + x.1 • V + x.2 • W) ''
      box 0 0 1 (ε*η)
    let A := (1+ε) • K
    have hBc : IsCompact B := hK.add (IsCompact.smul ε hRc)
    have hAc : IsCompact A := IsCompact.smul (1+ε) hK
    have hUc : IsCompact U := (box_compact _ _ _ _).image (by fun_prop)
    have hBsub : B ⊆ A := expanded_subset hv hR hε.le
    have hUsub : U ⊆ A := by
      rintro _ ⟨x,hx,rfl⟩
      have hu : 0 ≤ x.1 ∧ x.1 ≤ 1 := by simpa using hx.1
      have hvx : 0 ≤ x.2 ∧ x.2 ≤ ε*η := by simpa using hx.2
      let y := x.2/ε
      have hy0 : 0 ≤ y := div_nonneg hvx.1 hε.le
      have hy1 : y ≤ 1 := by
        apply (div_le_iff₀ hε).2
        nlinarith only [hvx.2,mul_le_mul_of_nonneg_left hη1 hε.le]
      have hP : p + x.1 • V ∈ K := hv.add_smul_sub_mem hp hq hu
      have hQ : p + y • W ∈ K := hv.add_smul_sub_mem hp hz ⟨hy0,hy1⟩
      rw [show A = K + ε • K by
        dsimp [A]
        rw [hv.add_smul (by norm_num : (0:ℝ) ≤ 1) hε.le,one_smul]]
      refine ⟨p+x.1 • V,hP,ε • (p+y • W),⟨p+y • W,hQ,rfl⟩,?_⟩
      have hy : ε*y = x.2 := by dsimp [y]; field_simp
      rw [smul_add,smul_smul,hy,add_smul,one_smul]
      abel
    have hBform (x : Plane) (hx : x ∈ B) : (1+ε)*m+ε*γ ≤ form α β x := by
      obtain ⟨v,hv',_,⟨w,hw,rfl⟩,rfl⟩ := hx
      rw [form_add,form_smul]
      nlinarith only [he.2.1 v hv',mul_le_mul_of_nonneg_left (hm'b w hw) hε.le]
    have hV : form α β V = 0 := by
      change α*(q.1-p.1)+β*(q.2-p.2)=0
      unfold form at hpm hqm
      linear_combination hqm-hpm
    have hW : form α β W = D := by
      change α*(z.1-p.1)+β*(z.2-p.2) = α*z.1+β*z.2-m
      unfold form at hpm
      linear_combination -hpm
    have hUform (x : Plane) (hx : x ∈ U) : form α β x < (1+ε)*m+ε*γ := by
      obtain ⟨y,hy,rfl⟩ := hx
      have hy2 : y.2 ≤ ε*η := by simpa using hy.2.2
      simp only [form_add,form_smul,hpm,hV,hW,mul_zero,add_zero]
      have h₁ := mul_le_mul_of_nonneg_right hy2 hD.le
      have h₂ := mul_lt_mul_of_pos_left hηγ hε
      nlinarith only [h₁,h₂]
    have hdisj : Disjoint B U := Set.disjoint_left.mpr fun x hxb hxu =>
      (not_lt_of_ge (hBform x hxb)) (hUform x hxu)
    have hsum := measureReal_mono (μ := (volume : Measure Plane))
      (union_subset hBsub hUsub) hAc.measure_lt_top.ne
    rw [measureReal_union hdisj hUc.isClosed.measurableSet hBc.measure_lt_top.ne
      hUc.measure_lt_top.ne] at hsum
    change area B + area U ≤ area A at hsum
    have hUarea : area U = ε*C := by
      dsimp [U,C]
      rw [affine_box_area _ _ _ (mul_nonneg hε.le hη.le)]
      ring
    have hAa : area A = (1+ε)^2 * area K := area_scale (by linarith)
    have hBa : area B = area K + ε * (a * projectionLength Prod.snd K +
        b * projectionLength Prod.fst K) + ε^2 * (a*b) :=
      area_expanded hK hv hn ha hb hε
    rw [hUarea,hAa,hBa] at hsum
    apply (mul_le_mul_iff_right₀ hε).mp
    have hmul := congrArg (fun x : ℝ => ε*x) heq
    nlinarith only [hsum,hmul]
  exact (not_le_of_gt hC) (linear_coefficient hlin)

/-- Actual Lebesgue-area premise and segment endpoints imply the exact two width
    equalities and proper-edge contacts consumed by SecondPair.lean. -/
theorem segment_widths_and_contacts_of_area_eq {K : Set Plane} (hK : IsCompact K)
    (hv : Convex ℝ K) {r t a b c s : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hR : box r t a b ⊆ K) (h0 : (0,0) ∈ K) (h1 : (c,-s) ∈ K)
    (heq : area K = (a*s+b*c)/2) :
    (HasWidth K Prod.fst c ∧ HasWidth K Prod.snd s) ∧
    (∀ α β m, ExposesEdge K α β m → ∃ p ∈ box r t a b, form α β p = m) := by
  let u := projectionLength Prod.fst K
  let v := projectionLength Prod.snd K
  have hu : HasWidth K Prod.fst u :=
    width_of_projection hK hv ⟨_,h0⟩ (LinearMap.fst ℝ ℝ ℝ)
  have hvw : HasWidth K Prod.snd v :=
    width_of_projection hK hv ⟨_,h0⟩ (LinearMap.snd ℝ ℝ ℝ)
  have hcu : c ≤ u := by
    simpa using hu.2 ⟨(c,-s),h1,(0,0),h0,rfl⟩
  have hsv : s ≤ v := by
    simpa using hvw.2 ⟨(0,0),h0,(c,-s),h1,rfl⟩
  have hbound : a*v+b*u ≤ 2*area K := weighted_width_bound hK hv ha.le hb.le hR
  have hwu : u = c := by
    by_contra! hn
    have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hcu (Ne.symm hn)) hb
    linarith only [hlt,mul_le_mul_of_nonneg_left hsv ha.le,hbound,heq]
  have hwv : v = s := by
    by_contra! hn
    have hlt := mul_lt_mul_of_pos_left (lt_of_le_of_ne hsv (Ne.symm hn)) ha
    linarith only [hlt,mul_le_mul_of_nonneg_left hcu hb.le,hbound,heq]
  refine ⟨⟨hwu ▸ hu,hwv ▸ hvw⟩, ?_⟩
  intro α β m he
  apply contact_of_weighted_width_eq hK hv ha.le hb.le hR _ he
  change 2*area K = a*v+b*u
  rw [hwu,hwv,heq]
  ring

end AreaContact

end

end D5.S3.Geometry.Convex.KhandhawitThresholdNonattainment
