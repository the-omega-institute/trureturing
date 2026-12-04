/- GID: D5/S3/Geometry/ProbabilityTransport/FirstPrimeCommonOffset
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/FirstPrimeCommonOffset
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A starting triangle and the fastest response segments give common-offset feasibility. -/

module

public import D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptHull
import all D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptHull
import all D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptLowerBoundary
import all D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Topology.Order.IntermediateValue

/-! The attainable paired responses with one time shared by every active rate. -/

set_option autoImplicit false

namespace D5.S3.Geometry.ProbabilityTransport.FirstPrimeCommonOffset

open Real Set
open D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity
  (X Y response sweptVertices startVertices upperSupport upper_boundary)
open D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptLowerBoundary
  (lowerRay lower_boundary x_pos rate_ray_antitone)
open D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptHull (vertical_mem time_ratio_le)

noncomputable section

private theorem singleton_subset {rates : Set ℝ} {d t t₀ t₁ : ℝ}
    (ht : t ∈ Icc t₀ t₁) : sweptVertices rates d t t ⊆ sweptVertices rates d t₀ t₁ := by
  intro p hp
  rcases hp with rfl | ⟨s, hs, u, hu, rfl⟩
  · exact mem_insert 0 _
  · obtain rfl : u = t := le_antisymm hu.2 hu.1
    exact mem_insert_of_mem _ ⟨s, hs, u, ht, rfl⟩

private theorem on_ray {v : ℝ × ℝ} (hv : 0 < v.1) {x : ℝ} (hx : x ∈ Icc 0 v.1) :
    (x, v.2 / v.1 * x) ∈ segment ℝ 0 v := by
  let q := x / v.1
  have hq : q ∈ Icc 0 1 := ⟨div_nonneg hx.1 hv.le, (div_le_one hv).2 hx.2⟩
  have hxq : q * v.1 = x := div_mul_cancel₀ _ hv.ne'
  have hmap : AffineMap.lineMap 0 v q = (x, v.2 / v.1 * x) := by
    rw [AffineMap.lineMap_apply_module, smul_zero, zero_add]
    apply Prod.ext
    · exact hxq
    · change q * v.2 = v.2 / v.1 * x
      dsimp [q]
      ring
  exact hmap ▸ lineMap_mem_segment ℝ 0 v hq

private theorem slow_ray_upper {rates : Set ℝ} {a b d t₀ t₁ : ℝ}
    (hd : 0 < d) (ht₀ : 0 < t₀) (h01 : t₀ ≤ t₁)
    (hlo : log 2 < a * t₀) (hhi : b * (t₁+d) ≤ log 3)
    (hbS : b ∈ rates) (hS : rates ⊆ Icc a b) :
    ∀ p ∈ convexHull ℝ (sweptVertices rates d t₀ t₁), p.2 ≤ lowerRay a d t₀ p.1 := by
  let m := Y a d t₀ / X a t₀
  have ha : 0 < a := pos_of_mul_pos_left ((log_pos (by norm_num : (1 : ℝ) < 2)).trans hlo) ht₀.le
  have hab := (hS hbS).1
  have hb := ha.trans_le hab
  have hc : b * (t₀+d) ≤ log 3 :=
    (mul_le_mul_of_nonneg_left (show t₀+d ≤ t₁+d by linarith only [h01]) hb.le).trans hhi
  have hlin : IsLinearMap ℝ (fun p : ℝ × ℝ => p.2 - m*p.1) := by
    constructor
    · intro p q
      simp only [Prod.fst_add, Prod.snd_add]
      ring
    · intro c p
      change c*p.2 - m*(c*p.1) = c*(p.2-m*p.1)
      ring
  have hhalf : Convex ℝ {p : ℝ × ℝ | p.2 ≤ m*p.1} := by
    convert convex_halfSpace_le hlin 0 using 1
    ext p
    exact sub_nonpos.symm
  apply convexHull_min _ hhalf
  intro p hp
  rcases hp with rfl | ⟨s, hs, t, ht, rfl⟩
  · simp
  have hs' := hS hs
  have hpos := ha.trans_le hs'.1
  have hstart := hlo.trans_le (mul_le_mul_of_nonneg_right hs'.1 ht₀.le)
  have hx := x_pos (hstart.trans_le (mul_le_mul_of_nonneg_left ht.1 hpos.le))
  have hslope := (rate_ray_antitone ht₀ hd hlo hc).antitoneOn ⟨le_rfl,hab⟩ hs' hs'.1
  have htime := time_ratio_le hpos hd hstart ht.1
  exact (div_le_iff₀ hx).mp (htime.trans hslope)

/-- Readings obtained from one admissible time and a convex mixture at that time. -/
@[expose] public def commonOffsetSet (rates : Set ℝ) (d t₀ t₁ : ℝ) : Set (ℝ × ℝ) :=
  ⋃ t ∈ Icc t₀ t₁, convexHull ℝ (sweptVertices rates d t t)

/-- The starting triangle together with the segments to the fastest responses. -/
@[expose] public def commonOffsetRegion (a b d t₀ t₁ : ℝ) : Set (ℝ × ℝ) :=
  convexHull ℝ (startVertices a b d t₀) ∪
    ⋃ t ∈ Icc t₀ t₁, segment ℝ 0 (response b d t)

/-- The exact common-offset region consists of the starting triangle and all fast segments. -/
public theorem common_offset_eq {rates : Set ℝ} {a b d t₀ t₁ : ℝ}
    (hd : 0 < d) (ht₀ : 0 < t₀) (h01 : t₀ ≤ t₁)
    (hlo : log 2 < a*t₀) (hhi : b*(t₁+d) < log 3)
    (haS : a ∈ rates) (hbS : b ∈ rates) (hS : rates ⊆ Icc a b) :
    commonOffsetSet rates d t₀ t₁ = commonOffsetRegion a b d t₀ t₁ := by
  let T := convexHull ℝ (startVertices a b d t₀)
  let U := ⋃ t ∈ Icc t₀ t₁, segment ℝ 0 (response b d t)
  let A := response a d t₀
  let B := response b d t₀
  let ray := fun t => lowerRay b d t
  have hab := (hS hbS).1
  have ha := pos_of_mul_pos_left ((log_pos (by norm_num : (1 : ℝ) < 2)).trans hlo) ht₀.le
  have hb := ha.trans_le hab
  have htL : t₀ ∈ Icc t₀ t₁ := ⟨le_rfl,h01⟩
  have hstart {t : ℝ} (ht : t₀ ≤ t) : log 2 < a*t :=
    hlo.trans_le (mul_le_mul_of_nonneg_left ht ha.le)
  have hfast {t : ℝ} (ht : t₀ ≤ t) : 0 < X b t :=
    x_pos ((hstart ht).trans_le (mul_le_mul_of_nonneg_right hab (ht₀.le.trans ht)))
  have hmono : Monotone (X b) := fun _ _ h =>
    sinh_strictMono.monotone (sub_le_sub_right (mul_le_mul_of_nonneg_left h hb.le) _)
  have h0 : (0 : ℝ × ℝ) ∈ startVertices a b d t₀ := mem_insert 0 _
  have hA : A ∈ startVertices a b d t₀ := by simp [A,startVertices]
  have hB : B ∈ startVertices a b d t₀ := by simp [B,startVertices]
  have htri : T ⊆ commonOffsetSet rates d t₀ t₁ := by
    intro p hp
    apply mem_iUnion₂.mpr ⟨t₀, htL, ?_⟩
    apply convexHull_mono _ hp
    intro q hq
    simp only [startVertices, mem_insert_iff, mem_singleton_iff] at hq
    rcases hq with rfl | rfl | rfl
    · exact mem_insert 0 _
    · exact mem_insert_of_mem _ ⟨a,haS,t₀,⟨le_rfl,le_rfl⟩,rfl⟩
    · exact mem_insert_of_mem _ ⟨b,hbS,t₀,⟨le_rfl,le_rfl⟩,rfl⟩
  have hsegments : U ⊆ commonOffsetSet rates d t₀ t₁ := by
    intro p hp
    obtain ⟨t, ht, hp⟩ := mem_iUnion₂.mp hp
    have hbmem : response b d t ∈ sweptVertices rates d t t :=
      mem_insert_of_mem _ ⟨b,hbS,t,⟨le_rfl,le_rfl⟩,rfl⟩
    exact mem_iUnion₂.mpr ⟨t,ht,segment_subset_convexHull (mem_insert 0 _) hbmem hp⟩
  apply le_antisymm _ (union_subset htri hsegments)
  intro p hp
  obtain ⟨t, ht, hp⟩ := mem_iUnion₂.mp hp
  obtain rfl | hab' := hab.eq_or_lt
  · apply Or.inr
    apply mem_iUnion₂.mpr ⟨t,ht,?_⟩
    rw [← convexHull_pair]
    apply convexHull_mono _ hp
    intro q hq
    rcases hq with rfl | ⟨s,hs,u,hu,rfl⟩
    · exact mem_insert 0 _
    · obtain rfl : s = a := le_antisymm (hS hs).2 (hS hs).1
      obtain rfl : u = t := le_antisymm hu.2 hu.1
      exact mem_insert_of_mem _ (mem_singleton _)
  have hK := convexHull_mono (𝕜 := ℝ) (singleton_subset ht) hp
  obtain ⟨hx, hbottom⟩ := (lower_boundary hd ht₀ h01 hlo hhi.le hbS hS).2.1 _ hK
  have fill {u : ℝ} (hu : u ∈ Icc t₀ t₁) (hux : p.1 ≤ X b u)
      (huy : p.2 ≤ ray u p.1) : p ∈ U := by
    have hc : ContinuousOn (fun v => ray v p.1) (Icc u t₁) := by
      unfold ray lowerRay response X Y
      dsimp only
      fun_prop (disch := intro v hv; exact (hfast (hu.1.trans hv.1)).ne')
    obtain ⟨v,hv,hvy⟩ := intermediate_value_Icc' hu.2 hc ⟨hbottom,huy⟩
    exact mem_iUnion₂.mpr ⟨v,⟨hu.1.trans hv.1,hv.2⟩,by
      have hseg := on_ray (v := response b d v) (hfast (hu.1.trans hv.1))
        ⟨hx.1,hux.trans (hmono hv.1)⟩
      change (p.1, ray v p.1) ∈ segment ℝ 0 (response b d v) at hseg
      simpa only [hvy,Prod.mk.eta] using hseg⟩
  by_cases hxB : p.1 ≤ B.1
  · by_cases hyB : p.2 ≤ ray t₀ p.1
    · exact Or.inr (fill htL hxB hyB)
    apply Or.inl
    have hlow : (p.1, ray t₀ p.1) ∈ T :=
      segment_subset_convexHull h0 hB (on_ray (hfast le_rfl) ⟨hx.1,hxB⟩)
    by_cases hxA : p.1 ≤ A.1
    · have hup := slow_ray_upper hd ht₀ h01 hlo hhi.le hbS hS _ hK
      have htop : (p.1, lowerRay a d t₀ p.1) ∈ T :=
        segment_subset_convexHull h0 hA (on_ray (x_pos hlo) ⟨hx.1,hxA⟩)
      simpa only [Prod.mk.eta] using
        vertical_mem (convex_convexHull ℝ _) hlow htop (le_of_not_ge hyB) hup
    · have hupper := upper_boundary hab' hd ht₀ h01 hlo hhi haS hbS hS
      have htop := (hupper.2.2.2 p.1 ⟨(lt_of_not_ge hxA).le,hxB⟩).2
      simpa only [Prod.mk.eta] using vertical_mem (convex_convexHull ℝ _)
        hlow htop (le_of_not_ge hyB) (hupper.2.2.1 _ hK)
  · apply Or.inr
    let u := (arsinh p.1 + log 2) / b
    have hxu : X b u = p.1 := by
      have hbu : b*u = arsinh p.1 + log 2 := by
        simpa only [mul_comm b u] using div_mul_cancel₀ (arsinh p.1 + log 2) hb.ne'
      simp [X,hbu]
    have h0u : t₀ ≤ u := by
      by_contra! hu
      exact hxB (hxu ▸ hmono hu.le)
    have htpos := ht₀.trans_le ht.1
    have htcap := (mul_le_mul_of_nonneg_left
      (show t+d ≤ t₁+d by have h := ht.2; linarith only [h]) hb.le).trans hhi.le
    have hxt : p.1 ≤ X b t :=
      ((lower_boundary hd htpos le_rfl (hstart ht.1) htcap hbS hS).2.1 _ hp).1.2
    have hut : u ≤ t := by
      have h := sinh_strictMono.le_iff_le.mp (hxu ▸ hxt : X b u ≤ X b t)
      change b*u-log 2 ≤ b*t-log 2 at h
      exact le_of_mul_le_mul_left (by linarith only [h]) hb
    have hu : u ∈ Icc t₀ t₁ := ⟨h0u,hut.trans ht.2⟩
    have htail := convexHull_mono (𝕜 := ℝ) (singleton_subset ⟨hut,ht.2⟩) hp
    have hupper := upper_boundary hab' hd (ht₀.trans_le h0u) hu.2 (hstart h0u) hhi haS hbS hS
    have hy := hupper.2.2.1 _ htail
    change p.2 ≤ upperSupport a b d u p.1 at hy
    have hyu : p.2 ≤ Y b d u := by
      simpa only [← hxu, upperSupport, response, sub_self, mul_zero, add_zero] using hy
    have hru : ray u p.1 = Y b d u := by
      change Y b d u / X b u * p.1 = Y b d u
      rw [← hxu, div_mul_cancel₀ _ (hfast h0u).ne']
    exact fill hu hxu.ge (hru.symm ▸ hyu)

end
end D5.S3.Geometry.ProbabilityTransport.FirstPrimeCommonOffset
