/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingZeroGap
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingZeroGap
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Convex.Function]
   utility: none
   digest: The optimal ratios and sharp normalized anchored gap have exact right limits at zero. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient

import Mathlib.Analysis.Convex.Function

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter
open scoped Topology

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingZeroGap
open AnchoredSamplingUniqueness (normalizedCost normalize_minimizer normalizedCost_strictConvex)
open AnchoredSamplingEndpointQuotient (quadraticGapQuotient scale_gap_quotient_unique)

private theorem tendsto_minimizers_of_pointwise_limit
    {ι : Type*} {l : Filter ι} {f : ι → ℝ → ℝ} {g : ℝ → ℝ} {a : ι → ℝ}
    {p q x : ℝ} (hp : 0 ≤ p) (hq : q ≤ 1) (hx : x ∈ Ioo p q)
    (hf : ∀ᶠ i in l, ConvexOn ℝ (Ioo 0 1) (f i) ∧ a i ∈ Ioo 0 1 ∧
      IsMinOn (f i) (Ioo 0 1) (a i))
    (hlim : ∀ r ∈ Ioo p q, Tendsto (fun i => f i r) l (𝓝 (g r)))
    (hmin : ∀ r ∈ Ioo p q, r ≠ x → g x < g r) :
    Tendsto a l (𝓝 x) := by
  obtain ⟨hpx, hxq⟩ := hx
  have hxr : x ∈ Ioo (0 : ℝ) 1 := ⟨hp.trans_lt hpx, hxq.trans_le hq⟩
  apply tendsto_order_unbounded ⟨q, hxq⟩ ⟨p, hpx⟩
  intro low high hl hh
  obtain ⟨u, hu₀, hux⟩ := exists_between (max_lt hl hpx)
  obtain ⟨v, hxv, hv₀⟩ := exists_between (lt_min hh hxq)
  have hu : u ∈ Ioo p q := ⟨(le_max_right low p).trans_lt hu₀, hux.trans hxq⟩
  have hv : v ∈ Ioo p q := ⟨hpx.trans hxv, hv₀.trans_le (min_le_right high q)⟩
  have hur : u ∈ Ioo (0 : ℝ) 1 := ⟨hp.trans_lt hu.1, hu.2.trans_le hq⟩
  have hvr : v ∈ Ioo (0 : ℝ) 1 := ⟨hp.trans_lt hv.1, hv.2.trans_le hq⟩
  have hleft := (hlim x ⟨hpx, hxq⟩).eventually_lt (hlim u hu) (hmin u hu hux.ne)
  have hright := (hlim x ⟨hpx, hxq⟩).eventually_lt (hlim v hv) (hmin v hv hxv.ne')
  filter_upwards [hf, hleft, hright] with i hi hiu hiv
  obtain ⟨hc, hai, ham⟩ := hi
  have hau : u < a i := by
    by_contra! hau
    rcases hau.lt_or_eq with hlt | heq
    · have hseg : u ∈ openSegment ℝ (a i) x := by
        rw [openSegment_eq_Ioo (hlt.trans hux)]
        exact ⟨hlt, hux⟩
      exact ((hc.lt_left_of_right_lt hai hxr hseg hiu).not_ge (ham hur))
    · exact hiu.not_ge (heq ▸ ham hxr)
  have hav : a i < v := by
    by_contra! hav
    rcases hav.lt_or_eq with hlt | heq
    · have hseg : v ∈ openSegment ℝ x (a i) := by
        rw [openSegment_eq_Ioo (hxv.trans hlt)]
        exact ⟨hxv, hlt⟩
      exact ((hc.lt_right_of_left_lt hxr hai hseg hiv).not_ge (ham hvr))
    · exact hiv.not_ge (heq.symm ▸ ham hxr)
  exact ⟨(le_max_left low p).trans_lt (hu₀.trans hau),
    hav.trans (hv₀.trans_le (min_le_left high q))⟩

private theorem normalizedCost_tendsto_zero
    {ι : Type*} {l : Filter ι} {t r : ι → ℝ} {x : ℝ}
    (ht : Tendsto t l (𝓝 0)) (hr : Tendsto r l (𝓝 x)) (hx : x ∈ Ioo 0 1) :
    Tendsto (fun i => normalizedCost (t i) (r i)) l (𝓝 (normalizedCost 0 x)) := by
  have h₁ : x ^ 2 * (1 - x) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ hx.1.ne') (sub_pos.mpr hx.2).ne'
  have h₂ : 4 * x ≠ 0 := mul_ne_zero (by norm_num) hx.1.ne'
  have c (v : ℝ) : Tendsto (fun _ : ι => v) l (𝓝 v) := tendsto_const_nhds
  have hs := (Real.continuous_sqrt.continuousAt (x := 1 - 0 * x)).tendsto.comp
    ((c 1).sub (ht.mul hr))
  exact (((c 1).add hs).div ((hr.pow 2).mul ((c 1).sub hr)) h₁).sub
    (ht.div ((c 4).mul hr) h₂)

private theorem cost_zero_sub_two_thirds {r : ℝ} (hr : r ∈ Ioo 0 1) :
    normalizedCost 0 r - normalizedCost 0 (2 / 3) =
      (3 * r - 2)^2 * (3 * r + 1) / (2 * (r^2 * (1 - r))) := by
  have h₁ := hr.1.ne'
  have h₂ := (sub_pos.mpr hr.2).ne'
  norm_num [normalizedCost]
  field_simp
  ring

private theorem gap_zero_eq {r : ℝ} (hr : r ∈ Ioo 0 1) (hne : r ≠ 2 / 3) :
    quadraticGapQuotient (normalizedCost 0) (2 / 3) r =
      9 * (3 * r + 1) / (2 * (r^2 * (1 - r))) := by
  rw [quadraticGapQuotient, ite_eq_right hne, cost_zero_sub_two_thirds hr,
    div_eq_iff (pow_ne_zero 2 (sub_ne_zero.mpr hne))]
  have heq : 3 * r - 2 = 3 * (r - 2 / 3) := by ring
  rw [heq, mul_pow]
  ring

private theorem gap_zero_sub_value {r : ℝ} (hr : r ∈ Ioo 0 1) (hne : r ≠ 2 / 3) :
    quadraticGapQuotient (normalizedCost 0) (2 / 3) r - (81 / 2 + 27 * Real.sqrt 3) =
      (Real.sqrt 3 * r - 1)^2 * ((27 + 18 * Real.sqrt 3) * r + 9) /
        (2 * (r^2 * (1 - r))) := by
  rw [gap_zero_eq hr hne]
  have h₁ := hr.1.ne'
  have h₂ := (sub_pos.mpr hr.2).ne'
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp
  have hs₃ : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by rw [pow_succ, hs]
  ring_nf
  rw [hs₃, hs]
  ring

private theorem quadraticGapQuotient_tendsto_zero
    {ι : Type*} {l : Filter ι} {t a r : ι → ℝ} {x : ℝ}
    (ht : Tendsto t l (𝓝 0)) (ha : Tendsto a l (𝓝 (2 / 3)))
    (hr : Tendsto r l (𝓝 x)) (hx : x ∈ Ioo 0 (2 / 3)) :
    Tendsto (fun i => quadraticGapQuotient (normalizedCost (t i)) (a i) (r i)) l
      (𝓝 (quadraticGapQuotient (normalizedCost 0) (2 / 3) x)) := by
  have hxr : x ∈ Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans (by norm_num)⟩
  have hevent := hr.eventually_lt ha hx.2
  have h₁ := normalizedCost_tendsto_zero ht hr hxr
  have h₂ := normalizedCost_tendsto_zero ht ha (by norm_num : (2 / 3 : ℝ) ∈ Ioo 0 1)
  rw [quadraticGapQuotient, ite_eq_right hx.2.ne]
  refine ((h₁.sub h₂).div ((hr.sub ha).pow 2) (pow_ne_zero 2 (sub_ne_zero.mpr hx.2.ne))).congr' ?_
  filter_upwards [hevent] with i hi
  rw [quadraticGapQuotient, ite_eq_right hi.ne]
  rfl

/-- Both interior minimizing selections and the attained normalized gap as the scale approaches zero. -/
theorem optimizer_limits_at_zero :
    let profile := normalizedCost
    ∀ a b : ℝ → ℝ,
      (∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (profile t) (Ioo 0 1) (a t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
        IsMinOn (quadraticGapQuotient (profile t) (a t)) (Ioo 0 1) (b t)) →
      Tendsto a (𝓝[Ioc 0 1] 0) (𝓝 (2 / 3)) ∧
      Tendsto b (𝓝[Ioc 0 1] 0) (𝓝 (1 / Real.sqrt 3)) ∧
      Tendsto (fun t => quadraticGapQuotient (profile t) (a t) (b t))
        (𝓝[Ioc 0 1] 0) (𝓝 (81 / 2 + 27 * Real.sqrt 3)) := by
  dsimp only
  intro a b ha hb
  have ht : Tendsto id (𝓝[Ioc (0 : ℝ) 1] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hcost : ∀ᶠ t in 𝓝[Ioc (0 : ℝ) 1] 0,
      ConvexOn ℝ (Ioo 0 1) (normalizedCost t) ∧ a t ∈ Ioo 0 1 ∧
        IsMinOn (normalizedCost t) (Ioo 0 1) (a t) := by
    filter_upwards [self_mem_nhdsWithin] with t h
    exact ⟨(normalizedCost_strictConvex h).convexOn, ha t h⟩
  have ha₀ : Tendsto a (𝓝[Ioc 0 1] 0) (𝓝 (2 / 3)) := by
    apply tendsto_minimizers_of_pointwise_limit (p := 0) (q := 1) (g := normalizedCost 0)
      le_rfl le_rfl (by norm_num) hcost
    · exact fun r hr => normalizedCost_tendsto_zero ht tendsto_const_nhds hr
    · intro r hr hne
      have hsq : 0 < (3 * r - 2)^2 := sq_pos_of_ne_zero (by
        intro h
        apply hne
        linarith)
      have hrp : 0 < 3 * r + 1 := by linarith [hr.1]
      have hd := div_pos (mul_pos hsq hrp)
        (mul_pos (by norm_num : (0 : ℝ) < 2)
          (mul_pos (sq_pos_of_pos hr.1) (sub_pos.mpr hr.2)))
      rw [← cost_zero_sub_two_thirds hr] at hd
      exact sub_pos.mp hd
  have hgap : ∀ᶠ t in 𝓝[Ioc (0 : ℝ) 1] 0,
      ConvexOn ℝ (Ioo 0 1) (quadraticGapQuotient (normalizedCost t) (a t)) ∧
        b t ∈ Ioo 0 1 ∧
          IsMinOn (quadraticGapQuotient (normalizedCost t) (a t)) (Ioo 0 1) (b t) := by
    filter_upwards [self_mem_nhdsWithin] with t h
    obtain ⟨c, hc, hopt, hconv, _⟩ := scale_gap_quotient_unique h
    have hc' : c ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hc.1], hc.2⟩
    have hcMin := normalize_minimizer h hc' ((hopt (c, 1)).mpr rfl).2
    have hEq := (normalizedCost_strictConvex h).eq_of_isMinOn (ha t h).2 hcMin (ha t h).1 hc'
    exact ⟨hEq.symm ▸ hconv.convexOn, hb t h⟩
  have hs : 0 < Real.sqrt 3 := Real.sqrt_pos_of_pos (by norm_num)
  have hsbound : (3 / 2 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hbmem : 1 / Real.sqrt 3 ∈ Ioo (0 : ℝ) (2 / 3) :=
    ⟨div_pos one_pos hs, (div_lt_iff₀ hs).2 (by linarith)⟩
  have hval : quadraticGapQuotient (normalizedCost 0) (2 / 3) (1 / Real.sqrt 3) =
      81 / 2 + 27 * Real.sqrt 3 := by
    have h := gap_zero_sub_value
      (show 1 / Real.sqrt 3 ∈ Ioo (0 : ℝ) 1 from ⟨hbmem.1, hbmem.2.trans (by norm_num)⟩)
      hbmem.2.ne
    have hcancel : Real.sqrt 3 * (1 / Real.sqrt 3) = 1 := by field_simp
    rw [hcancel, sub_self, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_mul, zero_div] at h
    exact sub_eq_zero.mp h
  have hb₀ : Tendsto b (𝓝[Ioc 0 1] 0) (𝓝 (1 / Real.sqrt 3)) := by
    apply tendsto_minimizers_of_pointwise_limit (p := 0) (q := 2 / 3)
      (g := quadraticGapQuotient (normalizedCost 0) (2 / 3)) le_rfl (by norm_num) hbmem hgap
    · exact fun r hr => quadraticGapQuotient_tendsto_zero ht ha₀ tendsto_const_nhds hr
    · intro r hr hne
      rw [hval]
      have hsq : 0 < (Real.sqrt 3 * r - 1)^2 := sq_pos_of_ne_zero (by
        intro h
        apply hne
        exact (eq_div_iff hs.ne').2 (by linarith))
      have hrp : 0 < r := hr.1
      have hl : 0 < (27 + 18 * Real.sqrt 3) * r + 9 := by positivity
      have hr₁ : r < 1 := hr.2.trans (by norm_num)
      have hd := div_pos (mul_pos hsq hl)
        (mul_pos (by norm_num : (0 : ℝ) < 2)
          (mul_pos (sq_pos_of_pos hr.1) (sub_pos.mpr hr₁)))
      rw [← gap_zero_sub_value ⟨hr.1, hr₁⟩ hr.2.ne] at hd
      exact sub_pos.mp hd
  exact ⟨ha₀, hb₀, hval ▸ quadraticGapQuotient_tendsto_zero ht ha₀ hb₀ hbmem⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingZeroGap
