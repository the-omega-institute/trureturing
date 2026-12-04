/- GID: D5/S3/Geometry/ProbabilityTransport/FirstPrimeTwoIntervalCertificate
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/FirstPrimeTwoIntervalCertificate
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Two closed intervals separate an infeasible point in the swept hull. -/

module

public import D5.S3.Geometry.ProbabilityTransport.FirstPrimeCommonOffset
import all D5.S3.Geometry.ProbabilityTransport.FirstPrimeCommonOffset
import all D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptHull
import all D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptLowerBoundary
import all D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.Topology.Order.IntermediateValue

/-! Strict separation on an exact split of the first-prime offset window. -/

set_option autoImplicit false

namespace D5.S3.Geometry.ProbabilityTransport.FirstPrimeTwoIntervalCertificate

open Real Set
open D5.S3.Geometry.ProbabilityTransport.FirstPrimeChordMonotonicity
  (X Y response sweptVertices startVertices upperSupport upper_boundary)
open D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptLowerBoundary
  (lowerRay lower_boundary x_pos)
open D5.S3.Geometry.ProbabilityTransport.FirstPrimeSweptHull
  (endpointHull endpoint_hull vertical_mem)
open D5.S3.Geometry.ProbabilityTransport.FirstPrimeCommonOffset
  (commonOffsetSet commonOffsetRegion common_offset_eq on_ray slow_ray_upper)

noncomputable section

/-- One linear functional gives a strict upper separation bound for all generators. -/
@[expose] public def HasSeparator (vertices : Set (ℝ × ℝ)) (p : ℝ × ℝ) : Prop :=
  ∃ L : (ℝ × ℝ) →ₗ[ℝ] ℝ, ∀ q ∈ vertices, L q < L p

private theorem affine_separator {vertices : Set (ℝ × ℝ)} {p : ℝ × ℝ} {m c : ℝ}
    (h : ∀ q ∈ vertices, q.2 ≤ m * q.1 + c) (hp : m * p.1 + c < p.2) :
    HasSeparator vertices p := by
  refine ⟨LinearMap.snd ℝ ℝ ℝ - m • LinearMap.fst ℝ ℝ ℝ, ?_⟩
  intro q hq
  change q.2 - m * q.1 < p.2 - m * p.1
  linarith only [h q hq, hp]

/-- Readouts admitting two strict certificates at a fast match and no full-window certificate. -/
@[expose] public def certificateRegion (rates : Set ℝ) (b d t₀ t₁ : ℝ) : Set (ℝ × ℝ) :=
  {p | (∃ u ∈ Icc t₀ t₁, (response b d u).1 = p.1 ∧
      HasSeparator (sweptVertices rates d t₀ u) p ∧
      HasSeparator (sweptVertices rates d u t₁) p) ∧
    ¬ HasSeparator (sweptVertices rates d t₀ t₁) p}

/-- The split at the matching fast first reading gives two strict certificates.
A readout in the swept hull has no strict certificate on the whole window. -/
public theorem exactly_two {rates : Set ℝ} {a b d t₀ t₁ : ℝ}
    (hd : 0 < d) (ht₀ : 0 < t₀) (h01 : t₀ ≤ t₁)
    (hlo : log 2 < a*t₀) (hhi : b*(t₁+d) < log 3)
    (haS : a ∈ rates) (hbS : b ∈ rates) (hS : rates ⊆ Icc a b) :
    convexHull ℝ (sweptVertices rates d t₀ t₁) \ commonOffsetSet rates d t₀ t₁ ⊆
      certificateRegion rates b d t₀ t₁ := by
  intro p hp
  obtain ⟨hp,hnot⟩ := hp
  let A := response a d t₀
  let B := response b d t₀
  let T := convexHull ℝ (startVertices a b d t₀)
  let ratio := fun t => lowerRay b d t p.1
  have hab := (hS hbS).1
  have ha := pos_of_mul_pos_left ((log_pos (by norm_num : (1 : ℝ) < 2)).trans hlo) ht₀.le
  have hb := ha.trans_le hab
  have hstart {t : ℝ} (ht : t₀ ≤ t) : log 2 < a*t :=
    hlo.trans_le (mul_le_mul_of_nonneg_left ht ha.le)
  have hmono : StrictMono (X b) := fun _ _ h =>
    sinh_strictMono (sub_lt_sub_right (mul_lt_mul_of_pos_left h hb) _)
  have hxpos {t : ℝ} (ht : t₀ ≤ t) : 0 < X b t :=
    x_pos ((hstart ht).trans_le (mul_le_mul_of_nonneg_right hab (ht₀.le.trans ht)))
  obtain ⟨hx,hbottom⟩ := (lower_boundary hd ht₀ h01 hlo hhi.le hbS hS).2.1 _ hp
  have hregion := common_offset_eq hd ht₀ h01 hlo hhi haS hbS hS
  rw [hregion] at hnot
  have htri : p ∉ T := fun ht => hnot (Or.inl ht)
  have need_gap {u : ℝ} (hu : u ∈ Icc t₀ t₁) (hfit : p.1 ≤ X b u) :
      ratio u < p.2 := by
    by_contra! hy
    have hc : ContinuousOn ratio (Icc u t₁) := by
      unfold ratio lowerRay response X Y
      dsimp only
      fun_prop (disch := intro v hv; exact (hxpos (hu.1.trans hv.1)).ne')
    obtain ⟨v,hv,hvy⟩ := intermediate_value_Icc' hu.2 hc ⟨hbottom,hy⟩
    have ht : v ∈ Icc t₀ t₁ := ⟨hu.1.trans hv.1,hv.2⟩
    have hs := on_ray (v := response b d v) (hxpos ht.1)
      ⟨hx.1,hfit.trans (hmono.monotone hv.1)⟩
    change (p.1, ratio v) ∈ segment ℝ 0 (response b d v) at hs
    exact hnot (Or.inr (mem_iUnion₂.mpr ⟨v,ht,by simpa only [hvy,Prod.mk.eta] using hs⟩))
  have hxB : B.1 < p.1 := by
    by_contra! hfit
    have hgap := need_gap ⟨le_rfl,h01⟩ hfit
    have h0 : (0 : ℝ × ℝ) ∈ startVertices a b d t₀ := mem_insert 0 _
    have hA : A ∈ startVertices a b d t₀ := by simp [A,startVertices]
    have hB : B ∈ startVertices a b d t₀ := by simp [B,startVertices]
    have hloT : (p.1, ratio t₀) ∈ T :=
      segment_subset_convexHull h0 hB (on_ray (hxpos le_rfl) ⟨hx.1,hfit⟩)
    by_cases hxA : p.1 ≤ A.1
    · have hup := slow_ray_upper hd ht₀ h01 hlo hhi.le hbS hS _ hp
      have htop : (p.1, lowerRay a d t₀ p.1) ∈ T :=
        segment_subset_convexHull h0 hA (on_ray (x_pos hlo) ⟨hx.1,hxA⟩)
      have hm := vertical_mem (convex_convexHull ℝ _) hloT htop hgap.le hup
      exact htri (by simpa only [Prod.mk.eta] using hm)
    · have hab' : a < b := by
        obtain he | hl := hab.eq_or_lt
        · change ¬ p.1 ≤ (response a d t₀).1 at hxA
          rw [he] at hxA
          exact (hxA hfit).elim
        · exact hl
      have hupper := upper_boundary hab' hd ht₀ h01 hlo hhi haS hbS hS
      have htop := (hupper.2.2.2 p.1 ⟨(lt_of_not_ge hxA).le,hfit⟩).2
      have hm := vertical_mem (convex_convexHull ℝ _) hloT htop hgap.le (hupper.2.2.1 _ hp)
      exact htri (by simpa only [Prod.mk.eta] using hm)
  let u := (arsinh p.1 + log 2) / b
  let M := response b d u
  have hxu : X b u = p.1 := by
    have hbu : b*u = arsinh p.1 + log 2 := by
      simpa only [mul_comm b u] using div_mul_cancel₀ (arsinh p.1 + log 2) hb.ne'
    simp [X,hbu]
  have h0u : t₀ < u := by
    apply hmono.lt_iff_lt.mp
    change X b t₀ < p.1 at hxB
    rwa [hxu]
  have hu1 : u ≤ t₁ := by
    apply hmono.le_iff_le.mp
    have h := hx.2
    change p.1 ≤ X b t₁ at h
    rwa [hxu]
  have hu : u ∈ Icc t₀ t₁ := ⟨h0u.le,hu1⟩
  have hyM : M.2 < p.2 := by
    have hgap := need_gap hu hxu.ge
    have heq : ratio u = Y b d u := by
      change Y b d u / X b u * p.1 = Y b d u
      rw [← hxu, div_mul_cancel₀ _ (hxpos hu.1).ne']
    change Y b d u < p.2
    rwa [heq] at hgap
  have hMpos : 0 < M.2 := by
    apply sinh_pos_iff.mpr
    have h := (hstart hu.1).trans_le (mul_le_mul_of_nonneg_right hab (ht₀.le.trans hu.1))
    have hd' := mul_pos hb hd
    nlinarith only [h,hd']
  have hBpos : 0 < B.2 := by
    apply sinh_pos_iff.mpr
    have h := hlo.trans_le (mul_le_mul_of_nonneg_right hab ht₀.le)
    have hd' := mul_pos hb hd
    nlinarith only [h,hd']
  have hxAB : A.1 ≤ B.1 :=
    sinh_strictMono.monotone (sub_le_sub_right (mul_le_mul_of_nonneg_right hab ht₀.le) _)
  have hyAB : A.2 ≤ B.2 := sinh_strictMono.monotone
    (sub_le_sub_right (mul_le_mul_of_nonneg_right hab (add_nonneg ht₀.le hd.le)) _)
  have hprefix : HasSeparator (sweptVertices rates d t₀ u) p := by
    let k := B.2 / (p.1-B.1)
    let L := k • LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ
    have hk : 0 ≤ k := div_nonneg hBpos.le (sub_nonneg.mpr hxB.le)
    have hkB : k*(p.1-B.1) = B.2 := div_mul_cancel₀ _ (sub_pos.mpr hxB).ne'
    have hyp := hMpos.trans hyM
    let vertices : Set (ℝ × ℝ) := {0,A,B,M}
    have hverts : vertices ⊆ {q | L q < L p} := by
      intro q hq
      simp only [vertices, mem_insert_iff, mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · change k*0+0 < k*p.1+p.2
        nlinarith only [mul_nonneg hk hx.1,hyp]
      · change k*A.1+A.2 < k*p.1+p.2
        have h := mul_le_mul_of_nonneg_left hxAB hk
        nlinarith only [h,hyAB,hkB,hyp]
      · change k*B.1+B.2 < k*p.1+p.2
        nlinarith only [hkB,hyp]
      · change k*M.1+M.2 < k*p.1+p.2
        rw [show M.1 = p.1 from hxu]
        linarith only [hyM]
    have hcap : b*(u+d) < log 3 := by
      have h : u+d ≤ t₁+d := by linarith only [hu1]
      exact (mul_le_mul_of_nonneg_left h hb.le).trans_lt hhi
    have he := endpoint_hull hd ht₀ hu.1 hlo hcap haS hbS hS
    refine ⟨L, fun q hq => ?_⟩
    have hmem : q ∈ endpointHull a b d t₀ u := he ▸ subset_convexHull ℝ _ hq
    change q ∈ convexHull ℝ vertices at hmem
    exact convexHull_min hverts (convex_halfSpace_lt L.isLinear (L p)) hmem
  have hsuffix : HasSeparator (sweptVertices rates d u t₁) p := by
    obtain he | hl := hab.eq_or_lt
    · let m := M.2/M.1
      have hm : m*p.1 = M.2 := by
        rw [← hxu]
        exact div_mul_cancel₀ _ (hxpos hu.1).ne'
      refine affine_separator (m := m) (c := 0) ?_ (by simpa only [add_zero,hm] using hyM)
      intro q hq
      have h := slow_ray_upper hd (ht₀.trans_le hu.1) hu.2 (hstart hu.1) hhi.le hbS hS q
        (subset_convexHull ℝ _ hq)
      rw [he] at h
      change q.2 ≤ m*q.1 at h
      simpa only [add_zero] using h
    · let N := response a d u
      let m := min ((M.2-N.2)/(M.1-N.1)) (M.2/M.1)
      let c := M.2 - m*M.1
      have h := upper_boundary hl hd (ht₀.trans_le hu.1) hu.2 (hstart hu.1) hhi haS hbS hS
      refine affine_separator (m := m) (c := c) ?_ ?_
      · intro q hq
        have huq := h.2.2.1 q (subset_convexHull ℝ _ hq)
        change q.2 ≤ M.2 + m*(q.1-M.1) at huq
        dsimp only [c]
        linarith only [huq]
      · dsimp only [c]
        rw [show M.1 = p.1 from hxu]
        linarith only [hyM]
  refine ⟨⟨u,hu,hxu,hprefix,hsuffix⟩, ?_⟩
  rintro ⟨L,hL⟩
  have h := convexHull_min hL (convex_halfSpace_lt L.isLinear (L p)) hp
  change L p < L p at h
  exact (lt_irrefl (L p)) h

end
end D5.S3.Geometry.ProbabilityTransport.FirstPrimeTwoIntervalCertificate
