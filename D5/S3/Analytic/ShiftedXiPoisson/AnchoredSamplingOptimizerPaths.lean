/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingOptimizerPaths
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingOptimizerPaths
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.ImplicitContDiff]
   utility: none
   digest: Both optimal sampling ratios have local C¹ extensions at unit scale. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient

import Mathlib.Analysis.Calculus.ImplicitContDiff

/-! Local dependence of both optimizing ratios on the scale. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths

open Set Filter
open scoped Topology ContDiff
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness
  (normalizedCost endpointFirstDerivative endpointSecondDerivative hasDerivAt_endpointResidual
    hasDerivAt_endpointFirstDerivative normalizedCost_strictConvex normalize_minimizer)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient
  (quadraticGapQuotient scale_gap_quotient_unique endpoint_gap_quotient_unique)

private theorem scaleGap_strictConvex {t a : ℝ} (ht : t ∈ Ioc 0 1)
    (ha : a ∈ Ioo 0 1) (hm : IsMinOn (normalizedCost t) (Ioo 0 1) a) :
    StrictConvexOn ℝ (Ioo 0 1) (quadraticGapQuotient (normalizedCost t) a) := by
  obtain ⟨r, hr, hu, hstrict, _⟩ := scale_gap_quotient_unique ht
  have hr' : r ∈ Ioo 0 1 := ⟨by linarith [hr.1], hr.2⟩
  have hrm := normalize_minimizer ht hr' ((hu (r,1)).mpr rfl).2
  have heq := (normalizedCost_strictConvex ht).eq_of_isMinOn hm hrm ha hr'
  rwa [heq]

private theorem hasDerivAt_F {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (normalizedCost 1) (endpointFirstDerivative x + 128*x) x := by
  have h := (hasDerivAt_endpointResidual hx).fun_add (((hasDerivAt_id x).pow 2).const_mul (64 : ℝ))
  convert h using 1
  · ext r
    change normalizedCost 1 r = normalizedCost 1 r - 64*r^2 + 64*r^2
    ring
  · change endpointFirstDerivative x + 128*x =
      endpointFirstDerivative x + 64*(2*x^(2-1)*1)
    ring

private theorem F_second_eq {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    iteratedDeriv 2 (normalizedCost 1) x = endpointSecondDerivative x + 128 := by
  have he : (fun y => endpointFirstDerivative y + 128*y) =ᶠ[nhds x] deriv (normalizedCost 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with y hy
    exact (hasDerivAt_F hy).deriv.symm
  have h := (hasDerivAt_endpointFirstDerivative hx).fun_add ((hasDerivAt_id x).const_mul (128 : ℝ))
  rw [show iteratedDeriv 2 (normalizedCost 1) x = deriv (deriv (normalizedCost 1)) x by
    simp [iteratedDeriv_eq_iterate, Function.iterate_succ_apply'] ]
  simpa using (h.congr_of_eventuallyEq he.symm).deriv

private def al : ℝ := 54341393 / 100000000
private def ah : ℝ := 54341394 / 100000000

private theorem test_optimum_bracket {a : ℝ} (ha : a ∈ Ioo 0 1)
    (hm : IsMinOn (normalizedCost 1) (Ioo 0 1) a) :
    1 - ah^2 < a ∧ a < 1 - al^2 := by
  let left := 1 - ah^2
  let right := 1 - al^2
  have hleft : left ∈ Ioo (0 : ℝ) 1 := by norm_num [left, ah]
  have hright : right ∈ Ioo (0 : ℝ) 1 := by norm_num [right, al]
  have hlow : deriv (normalizedCost 1) left < 0 := by
    rw [(hasDerivAt_F hleft).deriv]
    unfold endpointFirstDerivative
    rw [show 1 - left = ah^2 by simp [left], Real.sqrt_sq (show 0 ≤ ah by norm_num [ah])]
    norm_num [left, ah]
  have hhigh : 0 < deriv (normalizedCost 1) right := by
    rw [(hasDerivAt_F hright).deriv]
    unfold endpointFirstDerivative
    rw [show 1 - right = al^2 by simp [right], Real.sqrt_sq (show 0 ≤ al by norm_num [al])]
    norm_num [right, al]
  have hstat := (hm.isLocalMin (isOpen_Ioo.mem_nhds ha)).deriv_eq_zero
  have hmono := ((D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness.normalizedCost_strictConvex
    (t := 1) (by norm_num)).strictMonoOn_deriv (fun _ hx => (hasDerivAt_F hx).differentiableAt)).monotoneOn
  refine ⟨?_, ?_⟩
  · by_contra! h
    linarith [hmono ha hleft h]
  · by_contra! h
    linarith [hmono hright ha h]

private theorem optimum_value_bracket {a : ℝ} (ha : a ∈ Ioo 0 1)
    (hm : IsMinOn (normalizedCost 1) (Ioo 0 1) a) :
    (101699638 : ℝ) / 10000000 ≤ normalizedCost 1 a ∧
      normalizedCost 1 a ≤ (101699647 : ℝ) / 10000000 := by
  have hap : 0 < a := ha.1
  let s := Real.sqrt (1 - a)
  let rlo := 1 - ah^2
  let rhi := 1 - al^2
  obtain ⟨hr0, hr1⟩ := test_optimum_bracket ha hm
  have hr0' : rlo ≤ a := hr0.le
  have hr1' : a ≤ rhi := hr1.le
  have hal : 0 < al := by norm_num [al]
  have hah : 0 < ah := by norm_num [ah]
  have hrlo : 0 < rlo := by norm_num [rlo, ah]
  have hsq : s^2 = 1 - a := Real.sq_sqrt (by linarith [ha.2])
  have hs : 0 < s := Real.sqrt_pos.2 (by linarith [ha.2])
  have hl : al ≤ s := by
    by_contra! h
    nlinarith [sq_lt_sq' (by linarith) h]
  have hu : s ≤ ah := by
    by_contra! h
    nlinarith [sq_lt_sq' (by linarith) h]
  have hfracLo : (1 + al) / (rhi^2 * ah^2) ≤ (1 + s) / (a^2 * s^2) := by
    gcongr
  have hfracHi : (1 + s) / (a^2 * s^2) ≤ (1 + ah) / (rlo^2 * al^2) := by
    gcongr
  have hsubLo : 1 / (4 * rhi) ≤ 1 / (4 * a) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  have hsubHi : 1 / (4 * a) ≤ 1 / (4 * rlo) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  unfold normalizedCost
  simp only [one_mul]
  change _ ≤ (1 + s) / (a^2 * (1 - a)) - 1 / (4 * a) ∧ (1 + s) / (a^2 * (1 - a)) - 1 / (4 * a) ≤ _
  rw [← hsq]
  constructor
  · exact (show (101699638 : ℝ) / 10000000 ≤ (1 + al) / (rhi^2 * ah^2) - 1 / (4 * rlo) by
      norm_num [al, ah, rlo, rhi]).trans (sub_le_sub hfracLo hsubHi)
  · exact (sub_le_sub hfracHi hsubLo).trans
      (show (1 + ah) / (rlo^2 * al^2) - 1 / (4 * rhi) ≤ (101699647 : ℝ) / 10000000 by
        norm_num [al, ah, rlo, rhi])

private theorem offDiagonalDeriv {a r : ℝ} (hr : r ∈ Ioo 0 1) (hne : r ≠ a) :
    HasDerivAt (quadraticGapQuotient (normalizedCost 1) a)
      (((endpointFirstDerivative r + 128 * r) * (r - a) - 2 * (normalizedCost 1 r - normalizedCost 1 a))/
        (r - a)^3) r := by
  have hn : r - a ≠ 0 := sub_ne_zero.mpr hne
  have h1 := (hasDerivAt_F hr).sub_const (normalizedCost 1 a)
  have h2 := ((hasDerivAt_id r).sub_const a).pow 2
  have hh := HasDerivAt.fun_div h1 h2 (by change (r - a)^2 ≠ 0; exact pow_ne_zero 2 hn)
  have he : quadraticGapQuotient (normalizedCost 1) a =ᶠ[𝓝 r]
      (fun x => (normalizedCost 1 x - normalizedCost 1 a) / (x - a)^2) := by
    filter_upwards [isOpen_ne.mem_nhds hne] with x hx
    simp [quadraticGapQuotient, hx]
  convert hh.congr_of_eventuallyEq he using 1
  simp only [Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  field_simp [hn]

private def bl : ℝ := 64051 / 100000
private def bh : ℝ := 64052 / 100000

private theorem test_gap_optimum_bracket {a b : ℝ} (ha : a ∈ Ioo 0 1)
    (hb : b ∈ Ioo 0 1)
    (hm : IsMinOn (normalizedCost 1) (Ioo 0 1) a)
    (hmin : IsMinOn (quadraticGapQuotient (normalizedCost 1) a) (Ioo 0 1) b) :
    1 - bh^2 < b ∧ b < 1 - bl^2 := by
  let left := 1 - bh^2
  let right := 1 - bl^2
  have hl : left ∈ Ioo (0 : ℝ) 1 := by norm_num [left, bh]
  have hr : right ∈ Ioo (0 : ℝ) 1 := by norm_num [right, bl]
  obtain ⟨ha0, ha1⟩ := test_optimum_bracket ha hm
  obtain ⟨he0, he1⟩ := optimum_value_bracket ha hm
  have har : right < a := (show right < 1 - ah^2 by norm_num [right, bl, ah]).trans ha0
  have hal : left < a := (show left < right by norm_num [left, right, bh, bl]).trans har
  let Q := quadraticGapQuotient (normalizedCost 1) a
  have hdl := (offDiagonalDeriv hl hal.ne).deriv
  have hdr := (offDiagonalDeriv hr har.ne).deriv
  have hleft : deriv Q left < 0 := by
    change deriv (quadraticGapQuotient (normalizedCost 1) a) left < 0
    rw [hdl]
    have hneg : (left - a)^3 < 0 := by
      rw [pow_succ]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr hal.ne)) (sub_neg.mpr hal)
    apply div_neg_of_pos_of_neg _ hneg
    have hnorm : normalizedCost 1 left = (1 + bh) / (left^2 * bh^2) - 1 / (4 * left) := by
      unfold normalizedCost
      simp only [one_mul]
      rw [show 1 - left = bh^2 by simp [left], Real.sqrt_sq (show 0 ≤ bh by norm_num [bh])]
    rw [hnorm]
    unfold endpointFirstDerivative
    rw [show 1 - left = bh^2 by simp [left], Real.sqrt_sq (show 0 ≤ bh by norm_num [bh])]
    norm_num [left, bh, ah, al] at *
    linarith
  have hright : 0 < deriv Q right := by
    change 0 < deriv (quadraticGapQuotient (normalizedCost 1) a) right
    rw [hdr]
    have hneg : (right - a)^3 < 0 := by
      rw [pow_succ]
      exact mul_neg_of_pos_of_neg (sq_pos_of_ne_zero (sub_ne_zero.mpr har.ne)) (sub_neg.mpr har)
    apply div_pos_of_neg_of_neg _ hneg
    have hnorm : normalizedCost 1 right = (1 + bl) / (right^2 * bl^2) - 1 / (4 * right) := by
      unfold normalizedCost
      simp only [one_mul]
      rw [show 1 - right = bl^2 by simp [right], Real.sqrt_sq (show 0 ≤ bl by norm_num [bl])]
    rw [hnorm]
    unfold endpointFirstDerivative
    rw [show 1 - right = bl^2 by simp [right], Real.sqrt_sq (show 0 ≤ bl by norm_num [bl])]
    norm_num [right, bl, ah, al] at *
    linarith
  have hconv := scaleGap_strictConvex (t := 1) (by norm_num) ha hm
  refine ⟨?_, ?_⟩
  · by_contra! h
    rcases h.lt_or_eq with hb' | hb'
    · have hsl := hconv.convexOn.slope_le_of_hasDerivAt hb hl hb'
        (offDiagonalDeriv hl hal.ne)
      rw [slope_def_field] at hsl
      rw [← hdl] at hsl
      exact hleft.not_ge ((div_nonneg (sub_nonneg.mpr (hmin hl)) (sub_pos.mpr hb').le).trans hsl)
    · have hstat := (hmin.isLocalMin (isOpen_Ioo.mem_nhds hb)).deriv_eq_zero
      rw [hb'] at hstat
      exact hleft.ne hstat
  · by_contra! h
    rcases h.lt_or_eq with hb' | hb'
    · have hsl := hconv.convexOn.le_slope_of_hasDerivAt hr hb hb'
        (offDiagonalDeriv hr har.ne)
      rw [slope_def_field] at hsl
      rw [← hdr] at hsl
      exact hright.not_ge (hsl.trans (div_nonpos_of_nonpos_of_nonneg
        (sub_nonpos.mpr (hmin hr)) (sub_pos.mpr hb').le))
    · have hstat := (hmin.isLocalMin (isOpen_Ioo.mem_nhds hb)).deriv_eq_zero
      rw [← hb'] at hstat
      exact hright.ne' hstat

private theorem stationary_branch_matches
    {profile : ℝ → ℝ → ℝ} {a optimum : ℝ → ℝ}
    (hstrict : ∀ t ∈ Ioc (0 : ℝ) 1, StrictConvexOn ℝ (Ioo 0 1) (profile t))
    (hopt : ∀ t ∈ Ioc (0 : ℝ) 1, optimum t ∈ Ioo 0 1 ∧
      IsMinOn (profile t) (Ioo 0 1) (optimum t))
    (hlocal : ∀ᶠ t in 𝓝 (1 : ℝ), a t ∈ Ioo 0 1 ∧ HasDerivAt (profile t) 0 (a t)) :
    a =ᶠ[𝓝[Iic 1] 1] optimum := by
  have hpos : ∀ᶠ t in 𝓝[Iic 1] (1 : ℝ), 0 < t :=
    (show ∀ᶠ t in 𝓝 (1 : ℝ), 0 < t from Ioi_mem_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds
  have hle : ∀ᶠ t in 𝓝[Iic 1] (1 : ℝ), t ≤ 1 := self_mem_nhdsWithin
  filter_upwards [hpos, hle, hlocal.filter_mono nhdsWithin_le_nhds] with t ht₀ ht₁ ht
  have hconv := hstrict t ⟨ht₀, ht₁⟩
  obtain ⟨hoptMem, hoptMin⟩ := hopt t ⟨ht₀, ht₁⟩
  have hmin : IsMinOn (profile t) (Ioo 0 1) (a t) := by
    apply hconv.convexOn.isMinOn_of_rightDeriv_eq_zero
    · simpa only [interior_Ioo] using ht.1
    · exact ht.2.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _)
  exact hconv.eq_of_isMinOn hmin hoptMin ht.1 hoptMem

private theorem scalar_map_invertible {L : ℝ →L[ℝ] ℝ} (h : L 1 ≠ 0) :
    L.IsInvertible := by
  have he (x : ℝ) : L x = x * L 1 := by
    calc
      L x = L (x • (1 : ℝ)) := by simp [smul_eq_mul]
      _ = x * L 1 := by
        simpa only [smul_eq_mul] using L.map_smul x (1 : ℝ)
  let M := ContinuousLinearMap.toSpanSingleton ℝ (L 1)⁻¹
  apply ContinuousLinearMap.IsInvertible.of_inverse (g := M)
  · apply ContinuousLinearMap.ext
    intro x
    change L (x * (L 1)⁻¹) = x
    rw [he]
    field_simp [h]
  · apply ContinuousLinearMap.ext
    intro x
    change L x * (L 1)⁻¹ = x
    rw [he]
    field_simp [h]

private noncomputable def secondProfile (a s : ℝ) : ℝ :=
  (1 + s) * (6 / a^4 + 2 / a^3 + 2 / s^6) -
    (-2 / a^3 - 1 / a^2 + 1 / s^4) / s -
    (1 / a^2 + 1 / a + 1 / s^2) / (4 * s^3) - 1 / (2 * a^3)

private theorem second_profile_at_gap_minimizer_lower {b s : ℝ}
    (hb0 : (58973 : ℝ) / 100000 ≤ b) (hb1 : b ≤ (58975 : ℝ) / 100000)
    (hs0 : (64051 : ℝ) / 100000 ≤ s) (hs1 : s ≤ (64052 : ℝ) / 100000) :
    138 < secondProfile b s := by
  let blo : ℝ := 58973 / 100000
  let bhi : ℝ := 58975 / 100000
  let slo : ℝ := 64051 / 100000
  let shi : ℝ := 64052 / 100000
  have hb0' : blo ≤ b := hb0
  have hb1' : b ≤ bhi := hb1
  have hs0' : slo ≤ s := hs0
  have hs1' : s ≤ shi := hs1
  have hbl : 0 < blo := by norm_num [blo]
  have hsl : 0 < slo := by norm_num [slo]
  have hb : 0 < b := hbl.trans_le hb0'
  have hs : 0 < s := hsl.trans_le hs0'
  have hmain : (1 + slo) * (6 / bhi^4 + 2 / bhi^3 + 2 / shi^6) ≤
      (1 + s) * (6 / b^4 + 2 / b^3 + 2 / s^6) := by
    gcongr
  have hb' : -2 / b^3 - 1 / b^2 + 1 / s^4 ≤ (-6 : ℝ) := by
    have hb₃ := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2)
      (show 0 < b^3 by positivity) (show b^3 ≤ bhi^3 by gcongr)
    have hb₂ := one_div_le_one_div_of_le
      (show 0 < b^2 by positivity) (show b^2 ≤ bhi^2 by gcongr)
    have hss := one_div_le_one_div_of_le
      (show 0 < slo^4 by positivity) (show slo^4 ≤ s^4 by gcongr)
    norm_num [bhi, slo] at hb₃ hb₂ hss
    simp only [one_div, neg_div] at *
    linarith
  have hA : 1 / b^2 + 1 / b + 1 / s^2 ≤ (71 : ℝ) / 10 := by
    have hb₂ := one_div_le_one_div_of_le
      (show 0 < blo^2 by positivity) (show blo^2 ≤ b^2 by gcongr)
    have hb₁ := one_div_le_one_div_of_le hbl hb0'
    have hs₂ := one_div_le_one_div_of_le
      (show 0 < slo^2 by positivity) (show slo^2 ≤ s^2 by gcongr)
    norm_num [blo, slo] at hb₂ hb₁ hs₂
    simp only [one_div] at *
    linarith
  have hd : (-2 / b^3 - 1 / b^2 + 1 / s^4) / s ≤ (-6 : ℝ) / shi := by
    apply (div_le_div_of_nonneg_right hb' hs.le).trans
    rw [neg_div, neg_div]
    exact neg_le_neg (div_le_div_of_nonneg_left (by norm_num) hs hs1')
  have hcurv : (1 / b^2 + 1 / b + 1 / s^2) / (4 * s^3) ≤ ((71 : ℝ) / 10) / (4 * slo^3) :=
    (div_le_div_of_nonneg_right hA (by positivity)).trans
      (div_le_div_of_nonneg_left (by norm_num) (by positivity) (by gcongr))
  have hlast : 1 / (2 * b^3) ≤ 1 / (2 * blo^3) :=
    one_div_le_one_div_of_le (by positivity) (by gcongr)
  unfold secondProfile
  refine lt_of_lt_of_le ?_ (sub_le_sub (sub_le_sub (sub_le_sub hmain hd) hcurv) hlast)
  norm_num [blo, bhi, slo, shi]

private def costPair (p : ℝ × ℝ) : ℝ := normalizedCost p.1 p.2

private theorem costPair_smooth {p : ℝ × ℝ} (hr : p.2 ∈ Ioo 0 1)
    (hp : 0 < 1 - p.1 * p.2) : ContDiffAt ℝ 2 costPair p := by
  have hr₀ := hr.1.ne'
  have hr₁ := (sub_pos.mpr hr.2).ne'
  have hd := mul_ne_zero (pow_ne_zero 2 hr₀) hr₁
  have hd' := mul_ne_zero (by norm_num : (4 : ℝ) ≠ 0) hr₀
  have hs : ContDiffAt ℝ 2 (fun q : ℝ × ℝ => Real.sqrt (1 - q.1 * q.2)) p :=
    (Real.contDiffAt_sqrt hp.ne').comp p (by fun_prop)
  unfold costPair normalizedCost
  fun_prop

private theorem costRadial_smooth {p : ℝ × ℝ} (hr : p.2 ∈ Ioo 0 1)
    (hp : 0 < 1 - p.1 * p.2) :
    ContDiffAt ℝ 1 (fun q : ℝ × ℝ => deriv (normalizedCost q.1) q.2) p := by
  have hc := (costPair_smooth hr hp).fderiv_right (m := 1) (by norm_num)
  have he : (fun q : ℝ × ℝ => fderiv ℝ costPair q (0, 1)) =ᶠ[𝓝 p]
      (fun q : ℝ × ℝ => deriv (normalizedCost q.1) q.2) := by
    have hr' : ∀ᶠ q in 𝓝 p, q.2 ∈ Ioo (0 : ℝ) 1 :=
      continuousAt_snd (isOpen_Ioo.mem_nhds hr)
    have hp' : ∀ᶠ q : ℝ × ℝ in 𝓝 p, 0 < 1 - q.1 * q.2 :=
      (show ContinuousAt (fun q : ℝ × ℝ => 1 - q.1 * q.2) p by fun_prop) (Ioi_mem_nhds hp)
    filter_upwards [hr',hp'] with q hqr hqp
    rcases q with ⟨t, r⟩
    have hf := ((costPair_smooth (p := (t, r)) hqr hqp).differentiableAt (by norm_num)).hasFDerivAt
    have hcomp : HasFDerivAt (normalizedCost t)
        (fderiv ℝ costPair (t, r) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) r :=
      hf.comp r (hasFDerivAt_prodMk_right t r)
    exact hcomp.hasDerivAt.deriv.symm
  exact (hc.clm_apply contDiffAt_const).congr_of_eventuallyEq he.symm

private theorem costRadial_at_one {r : ℝ} (hr : r ∈ Ioo 0 1) :
    HasDerivAt (deriv (normalizedCost 1)) (endpointSecondDerivative r + 128) r := by
  have he : (fun y => endpointFirstDerivative y + 128 * y) =ᶠ[𝓝 r] deriv (normalizedCost 1) := by
    filter_upwards [isOpen_Ioo.mem_nhds hr] with y hy
    exact (hasDerivAt_F hy).deriv.symm
  have h := (hasDerivAt_endpointFirstDerivative hr).fun_add ((hasDerivAt_id r).const_mul (128 : ℝ))
  simpa using h.congr_of_eventuallyEq he.symm

private theorem costCurvature_profile {r : ℝ} (hr : r ∈ Ioo 0 1) :
    endpointSecondDerivative r + 128 = secondProfile r (Real.sqrt (1 - r)) := by
  let s := Real.sqrt (1 - r)
  have hs : 0 < s := Real.sqrt_pos.2 (sub_pos.mpr hr.2)
  have hsq : s^2 = 1 - r := Real.sq_sqrt (sub_pos.mpr hr.2).le
  unfold endpointSecondDerivative secondProfile
  change 6 * r⁻¹^4 * ((1 - r)⁻¹ + s⁻¹) -
    4 * r⁻¹^3 * ((1 - r)⁻¹^2 + s⁻¹^3 / 2) +
    r⁻¹^2 * (2 * (1 - r)⁻¹^3 + 3 * s⁻¹^5 / 4) - r⁻¹^3 / 2 - 128 + 128 =
    (1 + s) * (6 / r^4 + 2 / r^3 + 2 / s^6) - (-2 / r^3 - 1 / r^2 + 1 / s^4) / s -
      (1 / r^2 + 1 / r + 1 / s^2) / (4 * s^3) - 1 / (2 * r^3)
  have he : r = 1 - s^2 := by linarith
  rw [← hsq]
  field_simp [hr.1.ne', hs.ne']
  rw [he]
  ring


private theorem implicit_branch_with_derivative
    {equation : ℝ × ℝ → ℝ} {x y d : ℝ}
    (hsmooth : ContDiffAt ℝ 1 equation (x, y)) (hz : equation (x, y) = 0)
    (hd : HasDerivAt (fun w => equation (x, w)) d y) (hd0 : d ≠ 0) :
    ∃ branch : ℝ → ℝ, branch x = y ∧ ContDiffAt ℝ 1 branch x ∧
      (∀ᶠ t in 𝓝 x, equation (t, branch t) = 0) ∧
      HasDerivAt branch (-deriv (fun t => equation (t, y)) x / d) x := by
  let L := fderiv ℝ equation (x, y) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ
  let M := fderiv ℝ equation (x, y) ∘L ContinuousLinearMap.inl ℝ ℝ ℝ
  have hf := (hsmooth.differentiableAt (by norm_num)).hasFDerivAt
  have hL : HasFDerivAt (fun w => equation (x, w)) L y :=
    hf.comp y (hasFDerivAt_prodMk_right x y)
  have hM : HasFDerivAt (fun t => equation (t, y)) M x :=
    hf.comp x (hasFDerivAt_prodMk_left x y)
  have hL1 : L 1 = d := by rw [← hL.hasDerivAt.deriv, hd.deriv]
  have hM1 : M 1 = deriv (fun t => equation (t, y)) x := hM.hasDerivAt.deriv.symm
  have hinv : L.IsInvertible := scalar_map_invertible (hL1 ▸ hd0)
  have hn : (1 : ℕ∞ω) ≠ 0 := by norm_num
  refine ⟨hsmooth.implicitFunction hn hinv, hsmooth.implicitFunction_apply_self hn hinv,
    hsmooth.contDiffAt_implicitFunction hn hinv, ?_, ?_⟩
  · simpa only [hz] using hsmooth.eventually_apply_implicitFunction hn hinv
  · have hh := (hsmooth.hasStrictFDerivAt_implicitFunction hn hinv).hasFDerivAt.hasDerivAt
    convert hh using 1
    change -deriv (fun t => equation (t, y)) x / d = -(L.inverse (M 1))
    rw [← hM1, neg_div]
    congr 1
    symm
    apply hinv.inverse_apply_eq.mpr
    calc
      M 1 = (M 1 / d) * d := (div_mul_cancel₀ _ hd0).symm
      _ = L ((M 1 / d) * 1) := by
        simpa only [smul_eq_mul, hL1] using (L.map_smul (M 1 / d) 1).symm
      _ = L (M 1 / d) := by rw [mul_one]

private theorem cost_differentiableAt {t r : ℝ} (hr : r ∈ Ioo 0 1)
    (hp : 0 < 1 - t * r) : DifferentiableAt ℝ (normalizedCost t) r := by
  have h := ((costPair_smooth (p := (t, r)) hr hp).differentiableAt (by norm_num)).hasFDerivAt
  have h' : HasFDerivAt (normalizedCost t)
      (fderiv ℝ costPair (t, r) ∘L ContinuousLinearMap.inr ℝ ℝ ℝ) r :=
    h.comp r (hasFDerivAt_prodMk_right t r)
  exact h'.differentiableAt

private def gapStationaryEquation (a : ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (normalizedCost p.1) p.2 * (p.2 - a p.1) -
    2 * (normalizedCost p.1 p.2 - normalizedCost p.1 (a p.1))

private theorem gapStationaryEquation_smooth {a : ℝ → ℝ} {b : ℝ}
    (ha : ContDiffAt ℝ 1 a 1) (ha1 : a 1 ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1) :
    ContDiffAt ℝ 1 (gapStationaryEquation a) (1, b) := by
  have hb' : 0 < 1 - (1 : ℝ) * b := by simpa using sub_pos.mpr hb.2
  have ha' : 0 < 1 - (1 : ℝ) * a 1 := by simpa using sub_pos.mpr ha1.2
  have hd := costRadial_smooth (p := (1, b)) hb hb'
  have hcost : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => normalizedCost p.1 p.2) (1, b) :=
    (costPair_smooth (p := (1, b)) hb hb').of_le (by norm_num)
  have hp : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => (p.1, a p.1)) (1, b) :=
    contDiffAt_fst.prodMk (ha.comp (1, b) contDiffAt_fst)
  have hcostA : ContDiffAt ℝ 1 (fun p : ℝ × ℝ => normalizedCost p.1 (a p.1)) (1, b) := by
    have h := (costPair_smooth (p := (1, a 1)) ha1 ha').of_le
      (show (1 : ℕ∞ω) ≤ 2 by norm_num)
    exact h.comp (1, b) hp
  unfold gapStationaryEquation
  fun_prop

private theorem hasDerivAt_gap_of_off_diagonal {t a r : ℝ} (hne : r ≠ a)
    (hf : DifferentiableAt ℝ (normalizedCost t) r) :
    HasDerivAt (quadraticGapQuotient (normalizedCost t) a)
      (gapStationaryEquation (fun _ => a) (t, r) / (r - a)^3) r := by
  have hn : r - a ≠ 0 := sub_ne_zero.mpr hne
  have hnum := hf.hasDerivAt.sub_const (normalizedCost t a)
  have hden := ((hasDerivAt_id r).sub_const a).pow 2
  have hd := HasDerivAt.fun_div hnum hden (by change (r - a)^2 ≠ 0; exact pow_ne_zero 2 hn)
  have he : quadraticGapQuotient (normalizedCost t) a =ᶠ[𝓝 r]
      (fun x => (normalizedCost t x - normalizedCost t a) / (x - a)^2) := by
    filter_upwards [isOpen_ne.mem_nhds hne] with x hx
    simp [quadraticGapQuotient, hx]
  convert hd.congr_of_eventuallyEq he using 1
  simp only [gapStationaryEquation, Pi.pow_apply, id_eq, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_one]
  field_simp [hn]


private theorem endpoint_curvature_at_gap_minimum {a b : ℝ} (ha : a ∈ Ioo 0 1)
    (hb : b ∈ Ioo 0 1) (hm : IsMinOn (normalizedCost 1) (Ioo 0 1) a)
    (hn : IsMinOn (quadraticGapQuotient (normalizedCost 1) a) (Ioo 0 1) b) :
    138 < endpointSecondDerivative b + 128 := by
  obtain ⟨hlo, hhi⟩ := test_gap_optimum_bracket ha hb hm hn
  have hl : (58973 : ℝ) / 100000 ≤ b :=
    (show (58973 : ℝ) / 100000 ≤ 1 - bh^2 by norm_num [bh]).trans hlo.le
  have hu : b ≤ (58975 : ℝ) / 100000 :=
    hhi.le.trans (show 1 - bl^2 ≤ (58975 : ℝ) / 100000 by norm_num [bl])
  have hs : bl ≤ Real.sqrt (1 - b) := by
    rw [Real.le_sqrt (by norm_num [bl]) (sub_pos.mpr hb.2).le]
    linarith
  have hs' : Real.sqrt (1 - b) ≤ bh := by
    rw [Real.sqrt_le_left (by norm_num [bh])]
    linarith
  rw [costCurvature_profile hb]
  exact second_profile_at_gap_minimizer_lower hl hu hs hs'

private theorem gapStationaryEquation_radial {A : ℝ → ℝ} {a b : ℝ} (hA : A 1 = a)
    (hb : b ∈ Ioo 0 1) :
    HasDerivAt (fun r => gapStationaryEquation A (1, r))
      ((endpointSecondDerivative b + 128) * (b - a) - deriv (normalizedCost 1) b) b := by
  have hF := (hasDerivAt_F hb).differentiableAt.hasDerivAt
  have hD := costRadial_at_one hb
  have h := (hD.fun_mul ((hasDerivAt_id b).sub_const a)).fun_sub
    ((hF.sub_const (normalizedCost 1 a)).const_mul (2 : ℝ))
  simp only [gapStationaryEquation, hA]
  convert h using 1 <;> simp only [id, mul_one]
  ring

/-- Both optimizing inner ratios extend as C¹ functions through the unit scale. -/
theorem scale_optimizer_paths_at_one :
    let profile := normalizedCost
    ∀ a b : ℝ → ℝ,
      (∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (profile t) (Ioo 0 1) (a t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
        IsMinOn (quadraticGapQuotient (profile t) (a t)) (Ioo 0 1) (b t)) →
      ∃ A B : ℝ → ℝ,
        A 1 = a 1 ∧ B 1 = b 1 ∧ ContDiffAt ℝ 1 A 1 ∧ ContDiffAt ℝ 1 B 1 ∧
        A =ᶠ[𝓝[Iic 1] 1] a ∧ B =ᶠ[𝓝[Iic 1] 1] b ∧
        HasDerivAt A
          (-deriv (fun t => deriv (profile t) (a 1)) 1 /
            iteratedDeriv 2 (profile 1) (a 1)) 1 := by
  dsimp only
  intro a b hoptA hoptB
  have hunit : (1 : ℝ) ∈ Ioc 0 1 := by norm_num
  obtain ⟨ha, ham⟩ := hoptA 1 hunit
  obtain ⟨hb, hbm⟩ := hoptB 1 hunit
  obtain ⟨a₀, ha₀, hu, hv, hconv, b₀, ⟨hb₀, hb₀m, hk₀⟩, _⟩ := endpoint_gap_quotient_unique
  have ha₀' : a₀ ∈ Ioo 0 1 := ⟨by linarith [ha₀.1],ha₀.2⟩
  have hb₀' : b₀ ∈ Ioo 0 1 := ⟨hb₀.1, hb₀.2.trans (by norm_num)⟩
  have ha₀m := normalize_minimizer hunit ha₀' ((hu (a₀, 1)).mpr rfl).2
  have heqa : a 1 = a₀ :=
    (normalizedCost_strictConvex hunit).eq_of_isMinOn ham ha₀m ha ha₀'
  have heqb : b 1 = b₀ := hconv.eq_of_isMinOn (heqa ▸ hbm) hb₀m hb hb₀'
  have hba : b 1 < a 1 := by rw [heqa, heqb]; exact hb₀.2.trans hv
  let k := quadraticGapQuotient (normalizedCost 1) (a 1) (b 1)
  have hk : k ∈ Ico (64 : ℝ) 69 := by simpa only [k, heqa, heqb] using hk₀
  have hkda : k ≤ iteratedDeriv 2 (normalizedCost 1) (a 1) / 2 := by
    have hle : k ≤ quadraticGapQuotient (normalizedCost 1) (a 1) (a 1) := hbm ha
    simpa [quadraticGapQuotient] using hle
  have hca : 0 < endpointSecondDerivative (a 1) + 128 := by
    rw [F_second_eq ha] at hkda
    linarith [hk.1]
  have hcb : 138 < endpointSecondDerivative (b 1) + 128 :=
    endpoint_curvature_at_gap_minimum ha hb ham hbm
  have haStat := (ham.isLocalMin (isOpen_Ioo.mem_nhds ha)).deriv_eq_zero
  obtain ⟨A, hA, hAs, hAz, hAd⟩ := implicit_branch_with_derivative
    (x := (1 : ℝ)) (y := a 1)
    (costRadial_smooth (p := (1, a 1)) ha (by simpa using sub_pos.mpr ha.2))
    haStat (costRadial_at_one ha) hca.ne'
  have hAm : ∀ᶠ t in 𝓝 (1 : ℝ), A t ∈ Ioo 0 1 := by
    apply hAs.continuousAt
    rw [hA]
    exact isOpen_Ioo.mem_nhds ha
  have hAp : ∀ᶠ t in 𝓝 (1 : ℝ), 0 < 1 - t * A t := by
    have hcont : ContinuousAt (fun t : ℝ => 1 - t * A t) 1 := by
      have := hAs.continuousAt
      fun_prop
    apply hcont
    apply Ioi_mem_nhds
    simpa [hA] using sub_pos.mpr ha.2
  have hAe : A =ᶠ[𝓝[Iic 1] 1] a :=
    stationary_branch_matches (fun _ ht => normalizedCost_strictConvex ht) hoptA (by
      filter_upwards [hAm, hAp, hAz] with t ht htp hz
      exact ⟨ht, hz ▸ (cost_differentiableAt ht htp).hasDerivAt⟩)
  have hF1 := (hasDerivAt_F hb).differentiableAt
  have hQd := hasDerivAt_gap_of_off_diagonal hba.ne hF1
  have hQ0 := (hbm.isLocalMin (isOpen_Ioo.mem_nhds hb)).deriv_eq_zero
  rw [hQd.deriv, div_eq_zero_iff] at hQ0
  have hgap0 : gapStationaryEquation A (1, b 1) = 0 := by
    have hq := hQ0.resolve_right (pow_ne_zero 3 (sub_ne_zero.mpr hba.ne))
    simpa only [gapStationaryEquation, hA] using hq
  have hprod : deriv (normalizedCost 1) (b 1) = 2 * k * (b 1 - a 1) := by
    have hn : b 1 - a 1 ≠ 0 := sub_ne_zero.mpr hba.ne
    unfold k quadraticGapQuotient
    rw [ite_eq_right hba.ne]
    field_simp [hn]
    unfold gapStationaryEquation at hgap0
    simp only [hA] at hgap0
    linear_combination hgap0
  have hnonzero :
      (endpointSecondDerivative (b 1) + 128) * (b 1 - a 1) - deriv (normalizedCost 1) (b 1) ≠ 0 := by
    rw [hprod, ← sub_mul]
    exact mul_ne_zero (sub_pos.mpr (show 2 * k < endpointSecondDerivative (b 1) + 128 by
      linarith [hk.2])).ne' (sub_ne_zero.mpr hba.ne)
  obtain ⟨B, hB, hBs, hBz, _⟩ := implicit_branch_with_derivative
    (gapStationaryEquation_smooth hAs (hA.symm ▸ ha) hb) hgap0
    (gapStationaryEquation_radial hA hb) hnonzero
  have hBm : ∀ᶠ t in 𝓝 (1 : ℝ), B t ∈ Ioo 0 1 := by
    apply hBs.continuousAt
    rw [hB]
    exact isOpen_Ioo.mem_nhds hb
  have hBA : ∀ᶠ t in 𝓝 (1 : ℝ), B t < A t :=
    hBs.continuousAt.eventually_lt hAs.continuousAt (by simpa only [hA, hB] using hba)
  have hpos : ∀ᶠ t in 𝓝[Iic 1] (1 : ℝ), 0 < t :=
    (show ∀ᶠ t in 𝓝 (1 : ℝ), 0 < t from Ioi_mem_nhds zero_lt_one).filter_mono
      nhdsWithin_le_nhds
  have hle : ∀ᶠ t in 𝓝[Iic 1] (1 : ℝ), t ≤ 1 := self_mem_nhdsWithin
  have hBe : B =ᶠ[𝓝[Iic 1] 1] b := by
    filter_upwards [hAe, hpos, hle, hBA.filter_mono nhdsWithin_le_nhds,
      hBm.filter_mono nhdsWithin_le_nhds, hBz.filter_mono nhdsWithin_le_nhds]
      with t hta ht0 ht1 hlt hmem hzero
    have ht : t ∈ Ioc (0 : ℝ) 1 := ⟨ht0, ht1⟩
    have hs := scaleGap_strictConvex ht (hoptA t ht).1 (hoptA t ht).2
    have hf := cost_differentiableAt hmem
      (sub_pos.mpr ((mul_le_of_le_one_left hmem.1.le ht1).trans_lt hmem.2))
    have hd := hasDerivAt_gap_of_off_diagonal (show B t ≠ a t by rw [← hta]; exact hlt.ne) hf
    have hzero' : gapStationaryEquation (fun _ => a t) (t, B t) = 0 := by
      simpa only [gapStationaryEquation, ← hta] using hzero
    have hstat : HasDerivAt (quadraticGapQuotient (normalizedCost t) (a t)) 0 (B t) := by
      simpa only [hzero',zero_div] using hd
    have hmin : IsMinOn (quadraticGapQuotient (normalizedCost t) (a t)) (Ioo 0 1) (B t) :=
      hs.convexOn.isMinOn_of_rightDeriv_eq_zero (by simpa only [interior_Ioo] using hmem)
        (hstat.hasDerivWithinAt.derivWithin (uniqueDiffWithinAt_Ioi _))
    exact hs.eq_of_isMinOn hmin (hoptB t ht).2 hmem (hoptB t ht).1
  refine ⟨A, B, hA, hB, hAs, hBs, hAe, hBe, ?_⟩
  rwa [F_second_eq ha]


/-- Rational brackets for the two unit-scale square-root arguments. -/
theorem endpoint_optimizer_sqrt_brackets :
    let profile := normalizedCost 1
    ∀ {a b : ℝ}, a ∈ Ioo 0 1 → b ∈ Ioo 0 1 →
      IsMinOn profile (Ioo 0 1) a →
      IsMinOn (quadraticGapQuotient profile a) (Ioo 0 1) b →
      Real.sqrt (1 - a) ∈ Icc (54341393 / 100000000) (54341394 / 100000000) ∧
      Real.sqrt (1 - b) ∈ Icc (64051 / 100000) (64052 / 100000) := by
  dsimp only
  intro a b ha hb ham hbm
  obtain ⟨hAa, hAb⟩ := test_optimum_bracket ha ham
  obtain ⟨hBa, hBb⟩ := test_gap_optimum_bracket ha hb ham hbm
  change Real.sqrt (1 - a) ∈ Icc al ah ∧ Real.sqrt (1 - b) ∈ Icc bl bh
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [Real.le_sqrt (by norm_num [al]) (sub_pos.mpr ha.2).le]
    linarith
  · rw [Real.sqrt_le_left (by norm_num [ah])]
    linarith
  · rw [Real.le_sqrt (by norm_num [bl]) (sub_pos.mpr hb.2).le]
    linarith
  · rw [Real.sqrt_le_left (by norm_num [bh])]
    linarith

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingOptimizerPaths
