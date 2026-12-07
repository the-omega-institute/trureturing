/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingGlobalGapMinimum
   generality: G
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingGlobalGapMinimum
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingGlobalGapMinimum.gap_strictly_minimized_at_unit_scale; instance=D5/S3/Analytic/ShiftedXiPoisson/AnchoredSamplingGlobalGapMinimum.residual_curvature
   digest: The attained sharp normalized quadratic gap has its unique minimum at unit scale. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitCertificate
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingIntermediateGapComparison

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingGlobalGapMinimum

open Set
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingUniqueness (normalizedCost normalizedCost_strictConvex normalize_minimizer normalizedCost_sub_scale_convex
    threeDesignCost_scale_compare samplingCost_normalize)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingNearUnitCertificate
  (Err Rrr Rr H R F_radial F_radial_radial)

private noncomputable def numerator (u : ℝ) : ℝ :=
  let r := (1-u^2)*4/3
  let v := 1-r
  4*u^3*(1+u)*(6*v^2-4*r*v+2*r^2)
    - 4*(3/4)*u^2*(r^2*v-2*r*v^2) - (3/4)^2*r^2*v^2
    - 2*(3/4)*u^3*r*v^3 - 552*u^3*r^4*v^3

private theorem cell1 {u : ℝ} (hl : (1 / 2) ≤ u) (hh : u ≤ (3 / 4)) :
    0 ≤ numerator u := by
  have hL : 0 ≤ u - (1 / 2) := sub_nonneg.mpr hl
  have hH : 0 ≤ (3 / 4) - u := sub_nonneg.mpr hh
  calc
    0 ≤
      25769803776 * (u - (1 / 2)) ^ 0 * ((3 / 4) - u) ^ 17 +
      442381631488 * (u - (1 / 2)) ^ 1 * ((3 / 4) - u) ^ 16 +
      3549790470144 * (u - (1 / 2)) ^ 2 * ((3 / 4) - u) ^ 15 +
      (52922050150400 / 3) * (u - (1 / 2)) ^ 3 * ((3 / 4) - u) ^ 14 +
      (545587481018368 / 9) * (u - (1 / 2)) ^ 4 * ((3 / 4) - u) ^ 13 +
      (4111825595531264 / 27) * (u - (1 / 2)) ^ 5 * ((3 / 4) - u) ^ 12 +
      (70040663990730752 / 243) * (u - (1 / 2)) ^ 6 * ((3 / 4) - u) ^ 11 +
      (304189830722486272 / 729) * (u - (1 / 2)) ^ 7 * ((3 / 4) - u) ^ 10 +
      (338301272346066944 / 729) * (u - (1 / 2)) ^ 8 * ((3 / 4) - u) ^ 9 +
      (31943448114233344 / 81) * (u - (1 / 2)) ^ 9 * ((3 / 4) - u) ^ 8 +
      (183653871687565312 / 729) * (u - (1 / 2)) ^ 10 * ((3 / 4) - u) ^ 7 +
      (85402687038291968 / 729) * (u - (1 / 2)) ^ 11 * ((3 / 4) - u) ^ 6 +
      (9071904189054976 / 243) * (u - (1 / 2)) ^ 12 * ((3 / 4) - u) ^ 5 +
      (5247551478956032 / 729) * (u - (1 / 2)) ^ 13 * ((3 / 4) - u) ^ 4 +
      (444438413312000 / 729) * (u - (1 / 2)) ^ 14 * ((3 / 4) - u) ^ 3 +
      (1941424832512 / 81) * (u - (1 / 2)) ^ 15 * ((3 / 4) - u) ^ 2 +
      (659550896128 / 27) * (u - (1 / 2)) ^ 16 * ((3 / 4) - u) ^ 1 +
      (142359003136 / 27) * (u - (1 / 2)) ^ 17 * ((3 / 4) - u) ^ 0
      := by positivity
    _ = numerator u := by unfold numerator; ring

private theorem cell2 {u : ℝ} (hl : (3 / 4) ≤ u) (hh : u ≤ 1) :
    0 ≤ numerator u := by
  have hL : 0 ≤ u - (3 / 4) := sub_nonneg.mpr hl
  have hH : 0 ≤ 1 - u := sub_nonneg.mpr hh
  calc
    0 ≤
      (142359003136 / 27) * (u - (3 / 4)) ^ 0 * (1 - u) ^ 17 +
      (1393551736832 / 9) * (u - (3 / 4)) ^ 1 * (1 - u) ^ 16 +
      (170954431922176 / 81) * (u - (3 / 4)) ^ 2 * (1 - u) ^ 15 +
      (12441657058263040 / 729) * (u - (3 / 4)) ^ 3 * (1 - u) ^ 14 +
      (66730418041782272 / 729) * (u - (3 / 4)) ^ 4 * (1 - u) ^ 13 +
      (84531184745316352 / 243) * (u - (3 / 4)) ^ 5 * (1 - u) ^ 12 +
      (712200948248215552 / 729) * (u - (3 / 4)) ^ 6 * (1 - u) ^ 11 +
      (1519122826523574272 / 729) * (u - (3 / 4)) ^ 7 * (1 - u) ^ 10 +
      (834663771004731392 / 243) * (u - (3 / 4)) ^ 8 * (1 - u) ^ 9 +
      (3221023931049705472 / 729) * (u - (3 / 4)) ^ 9 * (1 - u) ^ 8 +
      (3245125766261768192 / 729) * (u - (3 / 4)) ^ 10 * (1 - u) ^ 7 +
      (283829206998056960 / 81) * (u - (3 / 4)) ^ 11 * (1 - u) ^ 6 +
      (57659514740015104 / 27) * (u - (3 / 4)) ^ 12 * (1 - u) ^ 5 +
      (26721082861944832 / 27) * (u - (3 / 4)) ^ 13 * (1 - u) ^ 4 +
      (1013583827697664 / 3) * (u - (3 / 4)) ^ 14 * (1 - u) ^ 3 +
      80292266115072 * (u - (3 / 4)) ^ 15 * (1 - u) ^ 2 +
      (35648228556800 / 3) * (u - (3 / 4)) ^ 16 * (1 - u) ^ 1 +
      824633720832 * (u - (3 / 4)) ^ 17 * (1 - u) ^ 0
      := by positivity
    _ = numerator u := by unfold numerator; ring

private theorem residual_curvature {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
    138 ≤ Err (3/4) r (Real.sqrt (1 - (3/4)*r)) := by
  let u := Real.sqrt (1 - (3/4)*r)
  have hu0 : 0 < 1 - (3/4)*r := by linarith [hr.2]
  have hup : 0 < u := Real.sqrt_pos.2 hu0
  have husq : u^2 = 1 - (3/4)*r := Real.sq_sqrt hu0.le
  have hul : (1/2 : ℝ) ≤ u := by
    apply (Real.le_sqrt (by norm_num) hu0.le).2
    nlinarith [hr.2]
  have huh : u ≤ 1 := by
    apply (Real.sqrt_le_left (by norm_num)).2
    linarith [hr.1]
  have hnum : 0 ≤ numerator u := by
    rcases le_total u (3/4) with h | h
    · exact cell1 hul h
    · exact cell2 h huh
  have hrq : (1-u^2)*4/3 = r := by linarith
  have hidentity :
      4*u^3*r^4*(1-r)^3 * (Err (3/4) r u - 138) = numerator u := by
    unfold numerator
    dsimp only
    rw [hrq]
    unfold Err Rrr Rr H R
    field_simp [hup.ne', hr.1.ne', (sub_pos.mpr hr.2).ne']
    ring
  rw [← hidentity] at hnum
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hnum
    (by positivity [hup, hr.1, sub_pos.mpr hr.2]))

private theorem residual_convex_at_three_quarters :
    ConvexOn ℝ (Ioo (0:ℝ) 1) (fun r => normalizedCost (3/4) r - 69*r^2) := by
  have hs {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) : 0 < 1 - (3/4)*r := by
    linarith [hr.2]
  have hfirst {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun x => normalizedCost (3/4) x - 69*x^2)
        (deriv (normalizedCost (3/4)) r - 138*r) r := by
    rw [(F_radial hr (hs hr)).deriv]
    convert (F_radial hr (hs hr)).fun_sub (((hasDerivAt_id r).pow 2).const_mul (69:ℝ)) using 1
    all_goals simp [id]
    ring
  have hsecond {r : ℝ} (hr : r ∈ Ioo (0:ℝ) 1) :
      HasDerivAt (fun x => deriv (normalizedCost (3/4)) x - 138*x)
        (Err (3/4) r (Real.sqrt (1 - (3/4)*r)) - 138) r := by
    convert (F_radial_radial hr (hs hr)).fun_sub ((hasDerivAt_id r).const_mul (138:ℝ)) using 1
    all_goals simp
  apply convexOn_of_hasDerivWithinAt2_nonneg
    (f' := fun x => deriv (normalizedCost (3/4)) x - 138*x)
    (f'' := fun r => Err (3/4) r (Real.sqrt (1 - (3/4)*r)) - 138)
    (convex_Ioo ..)
  · exact fun r hr => (hfirst hr).continuousAt.continuousWithinAt
  · exact fun r hr => (hfirst (interior_subset hr)).hasDerivWithinAt
  · exact fun r hr => (hsecond (interior_subset hr)).hasDerivWithinAt
  · exact fun r hr => sub_nonneg.mpr (residual_curvature (interior_subset hr))


/-- At small scales the normalized cost has a quadratic gap of at least 69. -/
private theorem residual_convex_for_small_scale {t : ℝ} (ht : t ≤ 3/4) :
    ConvexOn ℝ (Ioo (0:ℝ) 1) (fun r => normalizedCost t r - 69*r^2) := by
  have hh := normalizedCost_sub_scale_convex ht (by norm_num)
  apply (hh.add residual_convex_at_three_quarters).congr
  intro r _
  simp only [Pi.add_apply]
  ring


open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingEndpointQuotient
  (quadraticGapQuotient scale_gap_quotient_minimizer_left endpoint_gap_quotient_unique)
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingIntermediateGapComparison
  (gap_strictAntiOn_from_three_quarters)

private theorem quotient_minimizer_lt_anchor {t a b : ℝ} (ht : t ∈ Ioc (0 : ℝ) 1)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    (ham : IsMinOn (normalizedCost t) (Ioo 0 1) a)
    (hbm : IsMinOn (quadraticGapQuotient (normalizedCost t) a) (Ioo 0 1) b) :
    b < a := by
  obtain ⟨a₀, ha₀, huniq, _, _, hleft⟩ := scale_gap_quotient_minimizer_left ht
  have ha₀' : a₀ ∈ Ioo (0 : ℝ) 1 := ⟨(by norm_num : (0 : ℝ) < 2 / 3).trans ha₀.1, ha₀.2⟩
  have ha₀m := normalize_minimizer ht ha₀' ((huniq (a₀, 1)).mpr rfl).2
  have he := (normalizedCost_strictConvex ht).eq_of_isMinOn ham ha₀m ha ha₀'
  rw [he] at hbm ⊢
  exact hleft b hb hbm

private theorem small_scale_gap_lower {t a b : ℝ} (ht : t ∈ Ioc (0:ℝ) 1)
    (hsmall : t ≤ 3/4) (ha : a ∈ Ioo 0 1) (hb : b ∈ Ioo 0 1)
    (ham : IsMinOn (normalizedCost t) (Ioo 0 1) a)
    (hbm : IsMinOn (quadraticGapQuotient (normalizedCost t) a) (Ioo 0 1) b) :
    69 ≤ quadraticGapQuotient (normalizedCost t) a b := by
  have hba := quotient_minimizer_lt_anchor ht ha hb ham hbm
  have hrs : 0 < 1 - t * a := sub_pos.mpr ((mul_le_of_le_one_left ha.1.le ht.2).trans_lt ha.2)
  have hd := F_radial ha hrs
  have hstationary := (ham.isLocalMin (isOpen_Ioo.mem_nhds ha)).deriv_eq_zero
  have hd0 : HasDerivAt (normalizedCost t) 0 a := by
    convert hd using 1
    exact hstationary.symm.trans hd.deriv
  have hg : HasDerivAt (fun r => normalizedCost t r - 69*r^2) (-138*a) a := by
    convert hd0.fun_sub (((hasDerivAt_id a).pow 2).const_mul (69:ℝ)) using 1
    all_goals simp [id]
    ring
  have hs := (residual_convex_for_small_scale hsmall).slope_le_of_hasDerivAt hb ha hba hg
  rw [slope_def_field, div_le_iff₀ (sub_pos.mpr hba)] at hs
  rw [quadraticGapQuotient, ite_eq_right hba.ne, le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr hba.ne))]
  nlinarith only [hs]

private theorem endpoint_gap_upper {a b : ℝ}
    (ha : a ∈ Ioo 0 1)
    (ham : IsMinOn (normalizedCost 1) (Ioo 0 1) a)
    (hbm : IsMinOn (quadraticGapQuotient (normalizedCost 1) a) (Ioo 0 1) b) :
    quadraticGapQuotient (normalizedCost 1) a b < 69 := by
  obtain ⟨a₀, ha₀, huniq, _, _, h⟩ := endpoint_gap_quotient_unique
  have ha₀' : a₀ ∈ Ioo (0:ℝ) 1 := ⟨(by norm_num : (0:ℝ) < 2/3).trans ha₀.1, ha₀.2⟩
  have ht : (1:ℝ) ∈ Ioc 0 1 := by norm_num
  have ha₀m := normalize_minimizer ht ha₀' ((huniq (a₀, 1)).mpr rfl).2
  have he := (normalizedCost_strictConvex ht).eq_of_isMinOn ham ha₀m ha ha₀'
  rw [he] at hbm ⊢
  obtain ⟨b₀, ⟨hb₀, _, hv⟩, _⟩ := h
  exact (hbm ⟨hb₀.1, hb₀.2.trans (by norm_num)⟩).trans_lt hv.2

theorem gap_strictly_minimized_at_unit_scale :
    let profile := normalizedCost
    ∀ a b : ℝ → ℝ,
      (∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (profile t) (Ioo 0 1) (a t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
        IsMinOn (quadraticGapQuotient (profile t) (a t)) (Ioo 0 1) (b t)) →
      ∀ t ∈ Ioo (0:ℝ) 1,
        quadraticGapQuotient (profile 1) (a 1) (b 1) <
          quadraticGapQuotient (profile t) (a t) (b t) := by
  dsimp only
  intro a b ha hb t ht
  by_cases hsmall : t ≤ 3/4
  · have ht' : t ∈ Ioc (0:ℝ) 1 := Ioo_subset_Ioc_self ht
    have h1 : (1:ℝ) ∈ Ioc 0 1 := by norm_num
    exact (endpoint_gap_upper (ha 1 h1).1 (ha 1 h1).2 (hb 1 h1).2).trans_le
      (small_scale_gap_lower ht' hsmall (ha t ht').1 (hb t ht').1 (ha t ht').2 (hb t ht').2)
  · exact gap_strictAntiOn_from_three_quarters a b ha hb
      ⟨le_of_lt (lt_of_not_ge hsmall), ht.2.le⟩ (by norm_num) ht.2

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredOptimalSampling (threeDesignCost)

/-- The unit-scale quotient gives the greatest uniform coefficient for the original three-reading design cost. -/
theorem sharp_uniform_three_design_quadratic_gap :
    let profile := normalizedCost
    ∀ a b : ℝ → ℝ,
      (∀ t ∈ Ioc (0 : ℝ) 1, a t ∈ Ioo 0 1 ∧ IsMinOn (profile t) (Ioo 0 1) (a t)) →
      (∀ t ∈ Ioc (0 : ℝ) 1, b t ∈ Ioo 0 1 ∧
        IsMinOn (quadraticGapQuotient (profile t) (a t)) (Ioo 0 1) (b t)) →
    IsGreatest {k : ℝ | ∀ t ∈ Ioc (0 : ℝ) 1, ∀ x y : ℝ, 0 < x → x < y → y ≤ 1 →
      threeDesignCost t (a t) 1 + k * (8 - 2 * t) * (x / y - a t) ^ 2 ≤
        y ^ 3 * threeDesignCost t x y}
      (quadraticGapQuotient (profile 1) (a 1) (b 1)) := by
  dsimp only
  intro a b ha hb
  let k := quadraticGapQuotient (normalizedCost 1) (a 1) (b 1)
  have hunit : (1 : ℝ) ∈ Ioc 0 1 := by norm_num
  refine ⟨?_, ?_⟩
  · intro t ht x y hx hxy hy
    have hy_pos := hx.trans hxy
    have hratio : x / y ∈ Ioo (0 : ℝ) 1 := ⟨div_pos hx hy_pos, (div_lt_one hy_pos).2 hxy⟩
    have hscale : k ≤ quadraticGapQuotient (normalizedCost t) (a t) (b t) := by
      rcases ht.2.lt_or_eq with hlt | heq
      · exact (gap_strictly_minimized_at_unit_scale a b ha hb t ⟨ht.1, hlt⟩).le
      · subst t
        exact le_rfl
    have hgap : normalizedCost t (a t) + k * (x / y - a t) ^ 2 ≤
        normalizedCost t (x / y) := by
      by_cases heq : x / y = a t
      · rw [heq, sub_self]
        simp
      · have hquotient := hscale.trans ((hb t ht).2 hratio)
        rw [quadraticGapQuotient, ite_eq_right heq,
          le_div_iff₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr heq))] at hquotient
        linarith only [hquotient]
    refine le_trans ?_ (threeDesignCost_scale_compare ht hx hxy hy)
    rw [samplingCost_normalize ht (ha t ht).1, samplingCost_normalize ht hratio]
    have hfactor : 0 ≤ 8 - 2 * t := by linarith [ht.2]
    have hscaled := mul_le_mul_of_nonneg_left hgap hfactor
    change (8 - 2 * t) * normalizedCost t (a t) + t ^ 2 / 2 +
      k * (8 - 2 * t) * (x / y - a t) ^ 2 ≤
      (8 - 2 * t) * normalizedCost t (x / y) + t ^ 2 / 2
    nlinarith only [hscaled]
  · intro c hc
    have hba := quotient_minimizer_lt_anchor hunit (ha 1 hunit).1 (hb 1 hunit).1
      (ha 1 hunit).2 (hb 1 hunit).2
    have hsq := sq_pos_of_ne_zero (sub_ne_zero.mpr hba.ne)
    have hwitness := hc 1 hunit (b 1) 1 (hb 1 hunit).1.1 (hb 1 hunit).1.2 le_rfl
    rw [samplingCost_normalize hunit (ha 1 hunit).1,
      samplingCost_normalize hunit (hb 1 hunit).1] at hwitness
    simp only [div_one, one_pow, one_mul] at hwitness
    change c ≤ quadraticGapQuotient (normalizedCost 1) (a 1) (b 1)
    rw [quadraticGapQuotient, ite_eq_right hba.ne, le_div_iff₀ hsq]
    linarith only [hwitness]

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingGlobalGapMinimum
