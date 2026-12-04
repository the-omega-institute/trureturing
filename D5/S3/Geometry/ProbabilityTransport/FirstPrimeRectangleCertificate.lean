/- GID: D5/S3/Geometry/ProbabilityTransport/FirstPrimeRectangleCertificate
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/FirstPrimeRectangleCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two uniform certificates for a closed readout rectangle in the first-prime gap. -/

module

public import D5.S3.Geometry.ProbabilityTransport.FirstPrimeTwoIntervalCertificate
import all D5.S3.Geometry.ProbabilityTransport.FirstPrimeTwoIntervalCertificate
import all D5.S3.Geometry.ProbabilityTransport.FirstPrimeCommonOffset
import all D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptHull
import all D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptLowerBoundary
import all D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.SpecialFunctions.Arsinh

/-! Uniform separation of interval-valued paired readings in the strict first-prime window. -/

set_option autoImplicit false

namespace D5.S3.Geometry.ProbabilityTransport.FirstPrimeRectangleCertificate

open Real Set
open D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity
  (X Y response sweptVertices upper_boundary)
open D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptLowerBoundary
  (lowerRay lower_boundary x_pos)
open D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptHull
  (endpoint_hull vertical_mem)
open D5.S3.Geometry.ProbabilityTransport.FirstPrimeCommonOffset
  (commonOffsetSet slow_ray_upper singleton_subset)
open D5.S3.Geometry.ProbabilityTransport.FirstPrimeTwoIntervalCertificate
  (certificateRegion exactly_two)

noncomputable section

/-- One functional separates all generators from every observation in the rectangle. -/
@[expose] public def HasUniformSeparator (vertices rectangle : Set (ℝ × ℝ)) : Prop :=
  ∃ L : (ℝ × ℝ) →ₗ[ℝ] ℝ, ∀ q ∈ vertices, ∀ r ∈ rectangle, L q < L r

/-- The right-edge matching split gives two certificates, and the full window admits none. -/
@[expose] public def TwoUniformCertificates (rates : Set ℝ) (b d t₀ t₁ : ℝ)
    (l r : ℝ × ℝ) : Prop :=
  (∃ u ∈ Ioo t₀ t₁, (response b d u).1 = r.1 ∧
    HasUniformSeparator (sweptVertices rates d t₀ u) (Icc l r) ∧
    HasUniformSeparator (sweptVertices rates d u t₁) (Icc l r)) ∧
  ¬ HasUniformSeparator (sweptVertices rates d t₀ t₁) (Icc l r)

private theorem linear_vertical_diff (L : (ℝ × ℝ) →ₗ[ℝ] ℝ) (x y z : ℝ) :
    L (x,z) - L (x,y) = (z-y) * L (0,1) := by
  rw [← map_sub]
  have he : (x,z) - (x,y) = (z-y) • ((0,1) : ℝ × ℝ) := by
    ext <;> simp [smul_eq_mul]
  rw [he, map_smul, smul_eq_mul]

private theorem strict_on_hull {vertices : Set (ℝ × ℝ)} {p : ℝ × ℝ}
    {L : (ℝ × ℝ) →ₗ[ℝ] ℝ} (h : ∀ q ∈ vertices, L q < L p)
    {q : ℝ × ℝ} (hq : q ∈ convexHull ℝ vertices) : L q < L p :=
  convexHull_min h (convex_halfSpace_lt L.isLinear (L p)) hq

/-- The common-offset gap for closed readout boxes is exactly the gap between two
uniform half-window certificates and a uniform certificate on the full window. -/
public theorem exactly_two_uniform {rates : Set ℝ} {a b d t₀ t₁ : ℝ}
    (hd : 0 < d) (ht₀ : 0 < t₀) (h01 : t₀ ≤ t₁)
    (hlo : log 2 < a*t₀) (hhi : b*(t₁+d) < log 3)
    (haS : a ∈ rates) (hbS : b ∈ rates) (hS : rates ⊆ Icc a b)
    (l r : ℝ × ℝ) :
    (Disjoint (Icc l r) (commonOffsetSet rates d t₀ t₁) ∧
      ¬ Disjoint (Icc l r) (convexHull ℝ (sweptVertices rates d t₀ t₁))) ↔
    TwoUniformCertificates rates b d t₀ t₁ l r := by
  let C := Icc l r
  let K := convexHull ℝ (sweptVertices rates d t₀ t₁)
  let A := commonOffsetSet rates d t₀ t₁
  change (Disjoint C A ∧ ¬ Disjoint C K) ↔ TwoUniformCertificates rates b d t₀ t₁ l r
  unfold TwoUniformCertificates
  constructor
  · rintro ⟨hCA,hCK⟩
    rw [Set.not_disjoint_iff] at hCK
    obtain ⟨p,hpC,hpK⟩ := hCK
    have hpA : p ∉ A := fun hp => Set.disjoint_left.mp hCA hpC hp
    have hpoint : p ∈ certificateRegion rates b d t₀ t₁ := by
      rw [← exactly_two hd ht₀ h01 hlo hhi haS hbS hS]
      exact ⟨hpK,hpA⟩
    obtain ⟨⟨v,hv,hxv,_,⟨L,hL⟩⟩,_⟩ := hpoint
    change X b v = p.1 at hxv
    have hab := (hS hbS).1
    have ha := pos_of_mul_pos_left ((log_pos (by norm_num : (1 : ℝ) < 2)).trans hlo) ht₀.le
    have hb := ha.trans_le hab
    have hX : StrictMono (X b) := fun _ _ h =>
      sinh_strictMono (sub_lt_sub_right (mul_lt_mul_of_pos_left h hb) _)
    have hY : StrictMono (Y b d) := fun x y h => by
      apply sinh_strictMono
      have hd' : x+d < y+d := by linarith only [h]
      exact sub_lt_sub_right (mul_lt_mul_of_pos_left hd' hb) _
    have hstart {t : ℝ} (ht : t₀ ≤ t) : log 2 < a*t :=
      hlo.trans_le (mul_le_mul_of_nonneg_left ht ha.le)
    have hxpos {t : ℝ} (ht : t₀ ≤ t) : 0 < X b t :=
      x_pos ((hstart ht).trans_le (mul_le_mul_of_nonneg_right hab (ht₀.le.trans ht)))
    have hypos {t : ℝ} (ht : t₀ ≤ t) : 0 < Y b d t := by
      apply sinh_pos_iff.mpr
      have hs := (hstart ht).trans_le (mul_le_mul_of_nonneg_right hab (ht₀.le.trans ht))
      nlinarith only [hs, mul_pos hb hd]
    have hfast {t : ℝ} (ht : t ∈ Icc t₀ t₁) : response b d t ∈ A := by
      refine mem_iUnion₂.mpr ⟨t,ht,subset_convexHull ℝ _ ?_⟩
      exact Or.inr ⟨b,hbS,t,⟨le_rfl,le_rfl⟩,rfl⟩
    have hlower := lower_boundary hd ht₀ h01 hlo hhi.le hbS hS
    obtain ⟨hpx,hpy⟩ := hlower.2.1 p hpK
    have hvF : response b d t₁ ∈ sweptVertices rates d v t₁ :=
      Or.inr ⟨b,hbS,t₁,⟨hv.2.le,le_rfl⟩,rfl⟩
    have hv0 : (0 : ℝ × ℝ) ∈ sweptVertices rates d v t₁ := Or.inl rfl
    have hlowV : (p.1, lowerRay b d t₁ p.1) ∈ convexHull ℝ (sweptVertices rates d v t₁) :=
      segment_subset_convexHull hv0 hvF ((hlower.2.2 p.1 hpx).1)
    have hLlow := strict_on_hull hL hlowV
    have hcompare := linear_vertical_diff L p.1 (lowerRay b d t₁ p.1) p.2
    rw [Prod.mk.eta] at hcompare
    have hcoefficient : 0 < L (0,1) := by
      by_contra! h
      nlinarith only [hLlow, hcompare, mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hpy) h]
    have hzv : response b d v ∈ sweptVertices rates d v t₁ :=
      Or.inr ⟨b,hbS,v,⟨le_rfl,hv.2.le⟩,rfl⟩
    have hYv : Y b d v < p.2 := by
      have hs := hL (response b d v) hzv
      change L (X b v, Y b d v) < L p at hs
      rw [hxv] at hs
      have he := linear_vertical_diff L p.1 (Y b d v) p.2
      rw [Prod.mk.eta] at he
      by_contra! h
      nlinarith only [hs,he,mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hcoefficient.le]
    have hvlo : Y b d v < l.2 := by
      by_contra! h
      have hvC : response b d v ∈ C := by
        change (X b v,Y b d v) ∈ Icc l r
        rw [hxv]
        exact ⟨⟨hpC.1.1,h⟩,⟨hpC.2.1,hYv.le.trans hpC.2.2⟩⟩
      exact Set.disjoint_left.mp hCA hvC (hfast ⟨hv.1.le,hv.2.le⟩)
    have vertex_y {u : ℝ} (hu : t₀ ≤ u) {q : ℝ × ℝ}
        (hq : q ∈ sweptVertices rates d t₀ u) : q.2 ≤ Y b d u := by
      rcases hq with rfl | ⟨s,hs,t,ht,rfl⟩
      · exact (hypos hu).le
      · have hs' := hS hs
        have hspos := ha.trans_le hs'.1
        have htd : t+d ≤ u+d := by linarith only [ht.2]
        have hst := (mul_le_mul_of_nonneg_left htd hspos.le).trans
          (mul_le_mul_of_nonneg_right hs'.2 (add_nonneg (ht₀.le.trans hu) hd.le))
        exact sinh_strictMono.monotone (sub_le_sub_right hst _)
    have hpymax : p.2 ≤ Y b d t₁ :=
      convexHull_min (fun q hq => vertex_y h01 hq)
        (convex_halfSpace_le (LinearMap.snd ℝ ℝ ℝ).isLinear _) hpK
    let w := (arsinh l.2 + log 2)/b-d
    have hyw : Y b d w = l.2 := by
      have hbMul := div_mul_cancel₀ (arsinh l.2 + log 2) hb.ne'
      have he : b*(w+d) = arsinh l.2 + log 2 := by dsimp [w]; rw [sub_add_cancel, mul_comm, hbMul]
      simp [Y,he]
    have hvw : v < w := hY.lt_iff_lt.mp (hyw ▸ hvlo)
    have hw1 : w ≤ t₁ := hY.le_iff_le.mp (hyw ▸ hpC.1.2.trans hpymax)
    have hxw : r.1 < X b w := by
      by_contra! h
      have hwC : response b d w ∈ C := by
        change (X b w, Y b d w) ∈ Icc l r
        rw [hyw]
        exact ⟨⟨hpC.1.1.trans (hxv ▸ (hX hvw).le),le_rfl⟩,⟨h,hpC.1.2.trans hpC.2.2⟩⟩
      exact Set.disjoint_left.mp hCA hwC (hfast ⟨(hv.1.trans hvw).le,hw1⟩)
    let u := (arsinh r.1 + log 2)/b
    have hxu : X b u = r.1 := by
      have he : b*u = arsinh r.1 + log 2 := by
        simpa only [u,mul_comm b u] using div_mul_cancel₀ (arsinh r.1 + log 2) hb.ne'
      simp [X,he]
    have hvu : v ≤ u := hX.le_iff_le.mp (by simpa only [hxv,hxu] using hpC.2.1)
    have huw : u < w := hX.lt_iff_lt.mp (by simpa only [hxu] using hxw)
    have h0u := hv.1.trans_le hvu
    have hu1 := huw.trans_le hw1
    have hgap : Y b d u < l.2 := (hY huw).trans_le hyw.le
    let pR : ℝ × ℝ := (r.1,l.2)
    have hR : pR ∈ C := ⟨⟨hpC.1.1.trans hpC.2.1,le_rfl⟩,
      ⟨le_rfl,hpC.1.2.trans hpC.2.2⟩⟩
    have hz : r.1 ∈ Icc 0 (X b t₁) := ⟨hpx.1.trans hpC.2.1, hxu ▸ (hX hu1).le⟩
    have hfastU : response b d u ∈ K :=
      subset_convexHull ℝ _ (Or.inr ⟨b,hbS,u,⟨h0u.le,hu1.le⟩,rfl⟩)
    have hbelow := (hlower.2.1 _ hfastU).2
    change lowerRay b d t₁ (X b u) ≤ Y b d u at hbelow
    rw [hxu] at hbelow
    have hF : response b d t₁ ∈ K :=
      subset_convexHull ℝ _ (Or.inr ⟨b,hbS,t₁,⟨h01,le_rfl⟩,rfl⟩)
    have hden : 0 < X b t₁ - p.1 := sub_pos.mpr (hpC.2.1.trans_lt (hxu ▸ hX hu1))
    let θ := (r.1-p.1)/(X b t₁-p.1)
    have hθ : θ ∈ Icc 0 1 := ⟨div_nonneg (sub_nonneg.mpr hpC.2.1) hden.le,
      (div_le_iff₀ hden).mpr (by linarith only [hz.2])⟩
    let z := AffineMap.lineMap p (response b d t₁) θ
    have hzK : z ∈ K := (convex_convexHull ℝ _).segment_subset hpK hF (lineMap_mem_segment ℝ _ _ hθ)
    have hzX : z.1 = r.1 := by
      have hprod : θ*(X b t₁-p.1) = r.1-p.1 := div_mul_cancel₀ _ hden.ne'
      dsimp [z]
      rw [AffineMap.lineMap_apply_module]
      change (1-θ)*p.1+θ*X b t₁ = r.1
      linarith only [hprod]
    have hzY : l.2 ≤ z.2 := by
      dsimp [z]
      rw [AffineMap.lineMap_apply_module]
      change l.2 ≤ (1-θ)*p.2+θ*Y b d t₁
      have hn : 0 ≤ 1-θ := sub_nonneg.mpr hθ.2
      have hlin := add_le_add (mul_le_mul_of_nonneg_left hpC.1.2 hn)
        (mul_le_mul_of_nonneg_left (hpC.1.2.trans hpymax) hθ.1)
      linarith only [hlin]
    have hpRK : pR ∈ K :=
      vertical_mem (convex_convexHull ℝ _) ((hlower.2.2 r.1 hz).2)
        (by simpa only [← hzX,Prod.mk.eta] using hzK) (hbelow.trans hgap.le) hzY
    have hleft : HasUniformSeparator (sweptVertices rates d t₀ u) C := by
      refine ⟨LinearMap.snd ℝ ℝ ℝ, fun q hq s hs => ?_⟩
      exact (vertex_y h0u.le hq).trans_lt (hgap.trans_le hs.1.2)
    have affine_box {m : ℝ} (hm : 0 ≤ m)
        (hsupp : ∀ q ∈ sweptVertices rates d u t₁, q.2 ≤ Y b d u + m*(q.1-r.1)) :
        HasUniformSeparator (sweptVertices rates d u t₁) C := by
      refine ⟨LinearMap.snd ℝ ℝ ℝ - m • LinearMap.fst ℝ ℝ ℝ, fun q hq s hs => ?_⟩
      change q.2 - m*q.1 < s.2 - m*s.1
      nlinarith only [hsupp q hq, hgap, hs.1.2, mul_le_mul_of_nonneg_left hs.2.1 hm]
    have hright : HasUniformSeparator (sweptVertices rates d u t₁) C := by
      obtain he | hl := hab.eq_or_lt
      · let m := Y b d u / X b u
        have hm : 0 ≤ m := div_nonneg (hypos h0u.le).le (hxpos h0u.le).le
        have hmX : m*r.1 = Y b d u := by
          rw [← hxu]
          exact div_mul_cancel₀ _ (hxpos h0u.le).ne'
        apply affine_box hm
        intro q hq
        have h := slow_ray_upper hd (ht₀.trans h0u) hu1.le (hstart h0u.le) hhi.le hbS hS q
          (subset_convexHull ℝ _ hq)
        rw [he] at h
        change q.2 ≤ m*q.1 at h
        linarith only [h,hmX]
      · let m := min ((Y b d u-Y a d u)/(X b u-X a u)) (Y b d u/X b u)
        have hΔX : X a u < X b u := sinh_strictMono
          (sub_lt_sub_right (mul_lt_mul_of_pos_right hl (ht₀.trans h0u)) _)
        have hΔY : Y a d u < Y b d u := sinh_strictMono
          (sub_lt_sub_right (mul_lt_mul_of_pos_right hl (add_pos (ht₀.trans h0u) hd)) _)
        have hm : 0 ≤ m := le_min (div_nonneg (sub_nonneg.mpr hΔY.le) (sub_nonneg.mpr hΔX.le))
          (div_nonneg (hypos h0u.le).le (hxpos h0u.le).le)
        apply affine_box hm
        intro q hq
        have h := upper_boundary hl hd (ht₀.trans h0u) hu1.le (hstart h0u.le) hhi haS hbS hS
        have hq' := h.2.2.1 q (subset_convexHull ℝ _ hq)
        change q.2 ≤ Y b d u + m*(q.1-X b u) at hq'
        rwa [hxu] at hq'
    refine ⟨⟨u,⟨h0u,hu1⟩,hxu,hleft,hright⟩,?_⟩
    rintro ⟨L,hL⟩
    exact (lt_irrefl _) (strict_on_hull (fun q hq => hL q hq pR hR) hpRK)
  · rintro ⟨⟨u,hu,_,⟨L,hL⟩,⟨R,hR⟩⟩,hn⟩
    constructor
    · rw [Set.disjoint_left]
      intro p hpC hpA
      obtain ⟨t,ht,htp⟩ := mem_iUnion₂.mp hpA
      by_cases htu : t ≤ u
      · have hm := convexHull_mono (𝕜 := ℝ) (singleton_subset ⟨ht.1,htu⟩) htp
        exact (lt_irrefl _) (strict_on_hull (fun q hq => hL q hq p hpC) hm)
      · have hm := convexHull_mono (𝕜 := ℝ) (singleton_subset ⟨(lt_of_not_ge htu).le,ht.2⟩) htp
        exact (lt_irrefl _) (strict_on_hull (fun q hq => hR q hq p hpC) hm)
    · intro hdis
      let points : Set (ℝ × ℝ) := {0,response a d t₀,response b d t₀,response b d t₁}
      have hf : points.Finite := by simp [points]
      have hcompact : IsCompact K := by
        dsimp [K]
        rw [endpoint_hull hd ht₀ h01 hlo hhi haS hbS hS]
        exact hf.isCompact_convexHull ℝ
      have hconvC : Convex ℝ C := by
        change Convex ℝ (Icc (l.1,l.2) (r.1,r.2))
        rw [← Icc_prod_Icc]
        exact (convex_Icc l.1 r.1).prod (convex_Icc l.2 r.2)
      obtain ⟨L,x,y,hK,hxy,hC⟩ := geometric_hahn_banach_compact_closed
        (convex_convexHull ℝ _) hcompact hconvC isClosed_Icc hdis.symm
      exact hn ⟨L.toLinearMap, fun q hq p hp =>
        (hK q (subset_convexHull ℝ _ hq)).trans (hxy.trans (hC p hp))⟩

end
end D5.S3.Geometry.ProbabilityTransport.FirstPrimeRectangleCertificate
