/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapWeakGap/Localization
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Compactness and qualitative limits for fixed-cap weighted curvature. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureOuterCurvatureLimit
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedCappedCurvature
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedJointCurvatureLimit

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial PureAnchorCurvatureLimit WeightedCappedLimit

open Set
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureOuterCurvatureLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedCappedCurvature

theorem fixedCap_inner_hessian_nonneg {β c : ℝ} (hβ : 0 ≤ β) (hc : c ∈ Ioc (0 : ℝ) 1)
    {p : (ℝ × ℝ) × (ℝ × ℝ)} (hp : p ∈ cappedUnitDirections) :
    0 ≤ lineHessian (normalizeCost 0 β 0 c) p.1 p.2 := by
  rcases eq_or_lt_of_le hβ with hβ | hβ
  · subst β
    have h : normalizeCost 0 0 0 c = fun _ => 0 := by
      funext z
      simp [normalizeCost]
    rw [h]
    simp [lineHessian]
  · have h := (weighted_capped_curvature_bounds (α := 0) (β := β) (γ := 0)
      le_rfl hβ le_rfl hc).1
    dsimp only at h
    have hNorm := (normalize_modulus_iff hc).mp h
    have hBound := hessian_lower_of_normalized_convex ⟨hc.1.le,hc.2⟩ hNorm p hp
    exact (mul_nonneg (pow_nonneg hc.1.le 5) (div_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 81) hβ.le)
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 32) (pow_nonneg hc.1.le 5)))).trans hBound


theorem fixedCap_outer_hessian_nonneg {γ c : ℝ} (hγ : 0 ≤ γ) (hc : c ∈ Ioc (0 : ℝ) 1)
    {p : (ℝ × ℝ) × (ℝ × ℝ)} (hp : p ∈ cappedUnitDirections) :
    0 ≤ lineHessian (normalizeCost 0 0 γ c) p.1 p.2 := by
  rcases eq_or_lt_of_le hγ with hγ | hγ
  · subst γ
    have h : normalizeCost 0 0 0 c = fun _ => 0 := by
      funext z
      simp [normalizeCost]
    rw [h]
    simp [lineHessian]
  · rw [normalizeCost_pureOuter]
    have h := normalizedOuter_hessian_floor_extended hγ ⟨hc.1.le,hc.2⟩
      (show p.1 ∈ extendedOuterTriangle from ⟨hp.1.1.le,hp.1.2⟩) p.2
    have hu := hp.1.1
    have hv := hp.1.1.trans hp.1.2.1
    have hg := sub_pos.mpr hp.1.2.1
    exact (div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hγ.le)
      (by rw [hp.2]; norm_num)) (by positivity)).trans h

theorem hessian_add_weights {c α β γ : ℝ} (hc : c ∈ Ioc (0 : ℝ) 1)
    {p : (ℝ × ℝ) × (ℝ × ℝ)} (hp : p ∈ cappedUnitDirections) :
    lineHessian (normalizeCost α β γ c) p.1 p.2 =
      lineHessian (normalizeCost α 0 0 c) p.1 p.2 +
        β * lineHessian (normalizeCost 0 1 0 c) p.1 p.2 +
        γ * lineHessian (normalizeCost 0 0 1 c) p.1 p.2 := by
  have hz := mem_rationalDomain ⟨hc.1.le,hc.2⟩ hp.1
  have hDecomp : normalizeCost α β γ c = fun z =>
      (normalizeCost α 0 0 c z + β * normalizeCost 0 1 0 c z) + γ * normalizeCost 0 0 1 c z := by
    funext z
    simp [normalizeCost]
  have hAnchor := normalizeCost_slice_smoothAt (α := α) (β := 0) (γ := 0) hz
  have hInner := normalizeCost_slice_smoothAt (α := 0) (β := 1) (γ := 0) hz
  have hOuter := normalizeCost_slice_smoothAt (α := 0) (β := 0) (γ := 1) hz
  have hInnerScaled : ContDiffAt ℝ 2 (fun z => β * normalizeCost 0 1 0 c z) p.1 :=
    contDiffAt_const.mul hInner
  have hOuterScaled : ContDiffAt ℝ 2 (fun z => γ * normalizeCost 0 0 1 c z) p.1 :=
    contDiffAt_const.mul hOuter
  rw [hDecomp, lineHessian_add (hAnchor.add hInnerScaled) hOuterScaled,
    lineHessian_add hAnchor hInnerScaled]
  simp only [lineHessian, iteratedDeriv_const_mul_field]


open Filter Set Topology

private theorem tendsto_sInf_of_pointwise_tendsto_of_eventually_le {ι X : Type*}
    {l : Filter ι} {S : Set X} (hS : S.Nonempty)
    {f : X → ℝ} {F : ι → X → ℝ} {q : ℝ}
    (hq : IsGLB (f '' S) q)
    (hLower : ∀ᶠ i in l, ∀ x ∈ S, f x ≤ F i x)
    (hPointwise : ∀ x ∈ S, Tendsto (fun i => F i x) l (𝓝 (f x))) :
    Tendsto (fun i => sInf (F i '' S)) l (𝓝 q) := by
  have lower i (hi : ∀ x ∈ S, f x ≤ F i x) : q ∈ lowerBounds (F i '' S) := by
    rintro _ ⟨x,hx,rfl⟩
    exact (hq.1 ⟨x,hx,rfl⟩).trans (hi x hx)
  apply tendsto_order.2
  constructor
  · intro a ha
    filter_upwards [hLower] with i hi
    exact ha.trans_le (le_csInf (hS.image _) (lower i hi))
  · intro b hb
    obtain ⟨x,hx,hxb⟩ : ∃ x ∈ S, f x < b := by
      by_contra! h
      have hB : b ∈ lowerBounds (f '' S) := by
        rintro _ ⟨x,hx,rfl⟩
        exact h x hx
      exact hb.not_ge (hq.2 hB)
    filter_upwards [hLower,(hPointwise x hx).eventually (Iio_mem_nhds hxb)] with i hi hix
    exact (csInf_le ⟨q,lower i hi⟩ ⟨x,hx,rfl⟩).trans_lt hix


open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial PureAnchorCurvatureLimit WeightedCappedLimit

open private normalized_anchor_hessian_formula hessianQuadraticNumerator mixedEntry diagonalCurvature_unique_minimum from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
  (meanEntry gapEntry)
open private anchorCost_hessian_floor_open le_on_extended_anchor_triangle
  anchorCompactDirections_compact anchorCompactDirections extendedAnchorTriangle from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureAnchorCurvatureLimit
open private tendsto_readout_of_compact_level from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedJointCurvatureLimit

variable {c m : ℝ} {d : ℝ × ℝ}

private theorem collision_decomposition
    (hm : 0 < m) (hcm : c*m < 1) (hd : euclideanSquare d = 1) :
    let x := c*m
    lineHessian (normalizeCost 1 0 0 c) (m,m) d = diagonalCurvature c m +
      ((d.1+d.2)/2)^2 * (meanEntry x 0 - gapEntry x 0) / (m^5*(1-x)^3) := by
  let a := (d.1+d.2)/2
  let b := (d.2-d.1)/2
  have hd' : a^2+b^2=1/2 := by unfold euclideanSquare at hd; dsimp [a,b]; nlinarith
  have hdRep : (a-b,a+b)=d := by
    apply Prod.ext <;> dsimp [a,b] <;> ring
  have h := normalized_anchor_hessian_formula c m 0 a b hm (by simpa) hcm
  simp only [sub_zero, add_zero, hdRep, zero_div, zero_pow (by decide : (2:ℕ) ≠ 0),
    one_pow, mul_one] at h
  have hmixed : mixedEntry (c*m) 0 = 0 := by simp [mixedEntry]
  have hgap : gapEntry (c*m) 0 = (1-c*m)^2*(6*(c*m)^2-7*(c*m)+8) := by
    simp [gapEntry]
  dsimp only
  rw [h, hessianQuadraticNumerator, hgap, hmixed, diagonalCurvature]
  change _ = _ + a^2 * _ / _
  rw [show b^2=1/2-a^2 by linarith only [hd']]
  field_simp [hm.ne', (sub_pos.mpr hcm).ne']
  ring

private theorem collision_direction
    (hm : 0 < m) (hcm : c*m < 1) (hd : euclideanSquare d = 1) :
    diagonalCurvature c m ≤ lineHessian (normalizeCost 1 0 0 c) (m,m) d ∧
      (lineHessian (normalizeCost 1 0 0 c) (m,m) d = diagonalCurvature c m →
        d.1+d.2 = 0) := by
  have h := collision_decomposition hm hcm hd
  dsimp only at h
  have hpos : 0 < meanEntry (c*m) 0-gapEntry (c*m) 0 := by
    let x := c*m
    change 0 < meanEntry x 0-gapEntry x 0
    have hCube : 0 ≤ (1-x)^3 := pow_nonneg (sub_nonneg.mpr hcm.le) _
    norm_num [meanEntry,gapEntry]
    nlinarith only [hCube,sq_nonneg (1-x-15/46)]
  have hden : 0 < m^5*(1-c*m)^3 := mul_pos (pow_pos hm _) (pow_pos (sub_pos.mpr hcm) _)
  constructor
  · rw [h]
    exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (sq_nonneg _) hpos.le) hden.le)
  · rw [h]
    intro he
    by_contra! hne
    have hsq : 0 < ((d.1+d.2)/2)^2 := sq_pos_of_ne_zero (div_ne_zero hne (by norm_num))
    have := div_pos (mul_pos hsq hpos) hden
    linarith

private theorem cap_anchor_floor {c : ℝ} (hc : c ∈ Ioo 0 1)
    {z : ℝ × ℝ} (hz : z ∈ extendedAnchorTriangle) (d : ℝ × ℝ) :
    3 / (4 * z.1^2 * z.2) * euclideanSquare d ≤ lineHessian (normalizeCost 1 0 0 c) z d := by
  have hu : 0 < z.1 := hz.1
  have hv : 0 < z.2 := hu.trans_le hz.2.1
  have hs : 0 < 2 - c*z.1 - c*z.2 := by
    have h1 := mul_le_of_le_one_right hc.1.le (hz.2.1.trans hz.2.2)
    have h2 := mul_le_of_le_one_right hc.1.le hz.2.2
    linarith [hc.2]
  have hF : ContinuousAt (fun w : ℝ × ℝ => 3 / (4*w.1^2*w.2)*euclideanSquare d) z := by
    fun_prop (disch := positivity)
  have hP : ContinuousAt (fun w : ℝ × ℝ => (c,w,d)) z := by fun_prop
  have hH : ContinuousAt (fun w : ℝ × ℝ => lineHessian (normalizeCost 1 0 0 c) w d) z := by
    change ContinuousAt ((fun p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) =>
      lineHessian (normalizeCost 1 0 0 p.1) p.2.1 p.2.2) ∘ (fun w => (c,w,d))) z
    exact (anchorHessian_continuousAt (α := 1) (d := d)
        (show (c,z) ∈ anchorDomain from ⟨hu,hv,hs⟩)).comp (x := z) hP
  refine le_on_extended_anchor_triangle hz hF hH ?_
  intro w hw
  simpa using anchorCost_hessian_floor_open zero_lt_one ⟨hc.1.le,hc.2.le⟩ hw d

open private anchorRadialNumerator_strictAnti from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial

private theorem cap_minimum_equality {c rho : ℝ} (hc : c ∈ Ioo 0 1)
    (hr : 0 < rho) (hRoot : anchorRadialNumerator rho = 0)
    {z d : ℝ × ℝ} (hz : z ∈ extendedAnchorTriangle) (hd : euclideanSquare d = 1)
    (hEq : lineHessian (normalizeCost 1 0 0 c) z d = diagonalCurvature c (min 1 (rho/c))) :
    z = (min 1 (rho/c), min 1 (rho/c)) ∧ d.1+d.2 = 0 := by
  rcases eq_or_lt_of_le hz.2.1 with hDepth | hDepth
  · let m := z.1
    have hz' : z = (m,m) := Prod.ext rfl hDepth.symm
    rw [hz'] at hEq
    have hm : m ∈ Ioc (0 : ℝ) 1 := ⟨hz.1, hz.2.1.trans hz.2.2⟩
    have hcm : c*m < 1 := (mul_le_of_le_one_right hc.1.le hm.2).trans_lt hc.2
    obtain ⟨hBound,hDirection⟩ := collision_direction hm.1 hcm hd
    obtain ⟨_,hStrict⟩ := diagonalCurvature_unique_minimum hc hr hRoot
    have hmEq : m = min 1 (rho/c) := by
      by_contra hne
      exact (not_lt_of_ge (hEq ▸ hBound)) (hStrict m hm hne)
    refine ⟨hmEq ▸ hz', hDirection ?_⟩
    exact hEq.trans (congrArg (diagonalCurvature c) hmEq).symm
  · obtain ⟨r,_,hRoot',_,hNon⟩ := fixed_cap_anchor_global_infimum c hc
    have he : r = rho := anchorRadialNumerator_strictAnti.injective (hRoot'.trans hRoot.symm)
    subst r
    exact (hNon ⟨z.1,z.2,d,hz.1,hDepth,hz.2.2,hd,hEq.symm⟩).elim

private theorem fixed_cap_anchor_level_localization {ι : Type*} {l : Filter ι}
    {c rho : ℝ} (hc : c ∈ Ioo 0 1) (hr : 0 < rho)
    (hRoot : anchorRadialNumerator rho = 0) {p : ι → (ℝ × ℝ) × (ℝ × ℝ)}
    (hp : ∀ᶠ i in l, p i ∈ cappedUnitDirections)
    (hF : Tendsto (fun i => lineHessian (normalizeCost 1 0 0 c) (p i).1 (p i).2) l
      (𝓝 (diagonalCurvature c (min 1 (rho/c))))) :
    let m := min 1 (rho/c)
    Tendsto (fun i => ((p i).1,(p i).2.1+(p i).2.2)) l (𝓝 ((m,m),0)) := by
  let q := diagonalCurvature c (min 1 (rho/c))
  let M := max (q+1) 1
  let δ := 3 / (4*M)
  have hM : 0 < M := zero_lt_one.trans_le (le_max_right _ _)
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hqM : q < M := (lt_add_one q).trans_le (le_max_left _ _)
  have hK : ∀ᶠ i in l, p i ∈ anchorCompactDirections δ := by
    filter_upwards [hp,hF.eventually (Iio_mem_nhds hqM)] with i hi hSmall
    let z := (p i).1
    have hu : 0 < z.1 := hi.1.1
    have hv : 0 < z.2 := hu.trans hi.1.2.1
    have hz : z ∈ extendedAnchorTriangle := ⟨hu,hi.1.2.1.le,hi.1.2.2⟩
    have h := cap_anchor_floor hc hz (p i).2
    rw [hi.2,mul_one] at h
    have hU1 : z.1 ≤ 1 := hz.2.1.trans hz.2.2
    have hProd : 4*z.1^2*z.2 ≤ 4*z.1 := by
      have h1 := mul_le_of_le_one_right (show 0 ≤ 4*z.1^2 by positivity) hz.2.2
      have h2 := mul_le_of_le_one_right (show 0 ≤ 4*z.1 by positivity) hU1
      nlinarith only [h1,h2]
    have hLower : 3/(4*z.1) ≤ 3/(4*z.1^2*z.2) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) hProd
    have hlt : 3/(4*z.1) < M := hLower.trans_lt (h.trans_lt hSmall)
    have hδu : δ < z.1 := by
      dsimp [δ]
      apply (div_lt_iff₀ (by positivity : 0 < 4*M)).2
      have := (div_lt_iff₀ (by positivity : 0 < 4*z.1)).1 hlt
      nlinarith only [this]
    exact ⟨hδu.le,hz.2.1,hz.2.2,hi.2⟩
  have hContinuous : ContinuousOn
      (fun p : (ℝ × ℝ) × (ℝ × ℝ) => lineHessian (normalizeCost 1 0 0 c) p.1 p.2)
      (anchorCompactDirections δ) := by
    rintro ⟨z,d⟩ ⟨hu,huv,hv,hd⟩
    apply ContinuousAt.continuousWithinAt
    have hdom : (c,z) ∈ anchorDomain := by
      refine ⟨hδ.trans_le hu,hδ.trans_le (hu.trans huv),?_⟩
      have h1 := mul_le_of_le_one_right hc.1.le (huv.trans hv)
      have h2 := mul_le_of_le_one_right hc.1.le hv
      linarith [hc.2]
    have hMap : ContinuousAt (fun p : (ℝ × ℝ) × (ℝ × ℝ) => (c,p)) (z,d) := by fun_prop
    exact (anchorHessian_continuousAt (α := 1) (d := d) hdom).comp (x := (z,d)) hMap
  have hLevel : ∀ w ∈ anchorCompactDirections δ,
      lineHessian (normalizeCost 1 0 0 c) w.1 w.2 = q →
      w.1 = (min 1 (rho/c), min 1 (rho/c)) ∧ w.2.1+w.2.2 = 0 := by
    rintro ⟨z,d⟩ ⟨hu,huv,hv,hd⟩ hEq
    exact cap_minimum_equality hc hr hRoot ⟨hδ.trans_le hu,huv,hv⟩ hd hEq
  have hU : Tendsto (fun i => (p i).1.1) l (𝓝 (min 1 (rho/c))) := by
    apply tendsto_readout_of_compact_level (g := fun w => w.1.1)
      (anchorCompactDirections_compact hδ) hK hContinuous
      (continuous_fst.comp continuous_fst).continuousOn hF
    exact fun w hw he => congrArg Prod.fst (hLevel w hw he).1
  have hV : Tendsto (fun i => (p i).1.2) l (𝓝 (min 1 (rho/c))) := by
    apply tendsto_readout_of_compact_level (g := fun w => w.1.2)
      (anchorCompactDirections_compact hδ) hK hContinuous
      (continuous_snd.comp continuous_fst).continuousOn hF
    exact fun w hw he => congrArg Prod.snd (hLevel w hw he).1
  have hDirCont : Continuous (fun w : (ℝ × ℝ) × (ℝ × ℝ) => w.2.1+w.2.2) := by fun_prop
  have hDir : Tendsto (fun i => (p i).2.1+(p i).2.2) l (𝓝 0) := by
    apply tendsto_readout_of_compact_level (g := fun w => w.2.1+w.2.2)
      (anchorCompactDirections_compact hδ) hK hContinuous hDirCont.continuousOn hF
    exact fun w hw he => (hLevel w hw he).2
  exact (hU.prodMk_nhds hV).prodMk_nhds hDir

private theorem fixed_cap_weighted_level_localization {ι : Type*} {l : Filter ι}
    {c rho : ℝ} (hc : c ∈ Ioo 0 1)
    (hr : 0 < rho) (hRoot : anchorRadialNumerator rho = 0)
    {p : ι → (ℝ × ℝ) × (ℝ × ℝ)} {β γ : ι → ℝ}
    (hp : ∀ᶠ i in l, p i ∈ cappedUnitDirections)
    (hWeight : ∀ᶠ i in l, 0 ≤ β i ∧ 0 ≤ γ i)
    (hF : Tendsto (fun i => lineHessian (normalizeCost 1 (β i) (γ i) c) (p i).1 (p i).2) l
      (𝓝 (diagonalCurvature c (min 1 (rho/c))))) :
    let m := min 1 (rho/c)
    Tendsto (fun i => ((p i).1,(p i).2.1+(p i).2.2)) l (𝓝 ((m,m),0)) := by
  let q := diagonalCurvature c (min 1 (rho/c))
  have hc' : c ∈ Ioc 0 1 := ⟨hc.1,hc.2.le⟩
  obtain ⟨r,_,hRoot',hGLB,_⟩ := fixed_cap_anchor_global_infimum c hc
  have he : r = rho := anchorRadialNumerator_strictAnti.injective (hRoot'.trans hRoot.symm)
  subst r
  apply fixed_cap_anchor_level_localization hc hr hRoot hp
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (f := fun i => lineHessian (normalizeCost 1 0 0 c) (p i).1 (p i).2)
    (g := fun _ => q) tendsto_const_nhds hF
  · filter_upwards [hp] with i hi
    exact hGLB.1 ⟨(p i).1.1,(p i).1.2,(p i).2,hi.1.1,hi.1.2.1,hi.1.2.2,hi.2,rfl⟩
  · filter_upwards [hp,hWeight] with i hi hw
    rw [hessian_add_weights (α := 1) (β := β i) (γ := γ i) hc' hi]
    have hI := fixedCap_inner_hessian_nonneg (β := 1) zero_le_one hc' hi
    have hO := fixedCap_outer_hessian_nonneg (γ := 1) zero_le_one hc' hi
    exact (le_add_of_nonneg_right (mul_nonneg hw.1 hI)).trans
      (le_add_of_nonneg_right (mul_nonneg hw.2 hO))

theorem pure_anchor_glb_image {c rho : ℝ} (hc : c ∈ Ioo 0 1)
    (hRoot : anchorRadialNumerator rho=0) :
    IsGLB ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      lineHessian (normalizeCost 1 0 0 c) p.1 p.2) '' cappedUnitDirections)
      (diagonalCurvature c (min 1 (rho/c))) := by
  obtain ⟨r,_,hRoot',hGLB,_⟩ := fixed_cap_anchor_global_infimum c hc
  have he : r = rho := anchorRadialNumerator_strictAnti.injective (hRoot'.trans hRoot.symm)
  subst r
  have hImage :
      ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
        lineHessian (normalizeCost 1 0 0 c) p.1 p.2) '' cappedUnitDirections) =
      {value | ∃ u v : ℝ, ∃ d : ℝ × ℝ, 0 < u ∧ u < v ∧ v ≤ 1 ∧ euclideanSquare d = 1 ∧
        value = lineHessian (normalizeCost 1 0 0 c) (u,v) d} := by
    ext value
    constructor
    · rintro ⟨⟨⟨u,v⟩,d⟩,⟨⟨hu,huv,hv⟩,hd⟩,rfl⟩
      exact ⟨u,v,d,hu,huv,hv,hd,rfl⟩
    · rintro ⟨u,v,d,hu,huv,hv,hd,rfl⟩
      exact ⟨((u,v),d),⟨⟨hu,huv,hv⟩,hd⟩,rfl⟩
  rw [hImage]
  exact hGLB

private theorem feasible_nonempty : cappedUnitDirections.Nonempty := by
  exact ⟨((1/2,1),(1,0)),⟨⟨by norm_num,by norm_num,le_rfl⟩,by norm_num [euclideanSquare]⟩⟩

private theorem fixed_cap_weighted_infimum_tendsto {ι : Type*} {l : Filter ι}
    {c rho : ℝ} (hc : c ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho=0)
    {β γ : ι → ℝ} (hWeights : ∀ᶠ i in l, 0 ≤ β i ∧ 0 ≤ γ i)
    (hβ : Tendsto β l (𝓝 0)) (hγ : Tendsto γ l (𝓝 0)) :
    Tendsto (fun i => sInf ((fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      lineHessian (normalizeCost 1 (β i) (γ i) c) p.1 p.2) '' cappedUnitDirections)) l
      (𝓝 (diagonalCurvature c (min 1 (rho/c)))) := by
  have hc' : c ∈ Ioc 0 1 := ⟨hc.1,hc.2.le⟩
  apply tendsto_sInf_of_pointwise_tendsto_of_eventually_le (l := l) feasible_nonempty
    (pure_anchor_glb_image hc hRoot)
  · filter_upwards [hWeights] with i hi p hp
    rw [hessian_add_weights (α := 1) (β := β i) (γ := γ i) hc' hp]
    have hI := fixedCap_inner_hessian_nonneg (β := 1) zero_le_one hc' hp
    have hO := fixedCap_outer_hessian_nonneg (γ := 1) zero_le_one hc' hp
    exact (le_add_of_nonneg_right (mul_nonneg hi.1 hI)).trans
      (le_add_of_nonneg_right (mul_nonneg hi.2 hO))
  · intro p hp
    let A := lineHessian (normalizeCost 1 0 0 c) p.1 p.2
    let I := lineHessian (normalizeCost 0 1 0 c) p.1 p.2
    let O := lineHessian (normalizeCost 0 0 1 c) p.1 p.2
    have hT : Tendsto (fun i => A+β i*I+γ i*O) l (𝓝 A) := by
      simpa using (((tendsto_const_nhds : Tendsto (fun _ : ι => A) l (𝓝 A)).add
        (hβ.mul_const I)).add (hγ.mul_const O))
    exact hT.congr (fun i => (hessian_add_weights (α := 1) (β := β i) (γ := γ i) hc' hp).symm)

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
