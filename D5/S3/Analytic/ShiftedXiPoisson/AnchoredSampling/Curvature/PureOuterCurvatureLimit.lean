/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureOuterCurvatureLimit
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureOuterCurvatureLimit
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas]
   utility: none
   digest: The pure outer small-cap curvature has a sharp limiting coefficient attained at the extended depth boundary. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit

set_option autoImplicit false
set_option relaxedAutoImplicit false

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit (cappedUnitDirections limitingCost lineHessian
    normalizeCost normalize_modulus_iff euclideanSquare
    directionalHessian_continuousAt line_second_eq_second_frechet lineHessian_exp_log_floor
    openUnitTriangle isOpen_openUnitTriangle convex_openUnitTriangle
    normalized_convex_of_hessian_lower hessian_lower_of_normalized_convex)
open Set Filter Topology

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureOuterCurvatureLimit

private def normalizedOuter (γ c : ℝ) (z : ℝ × ℝ) : ℝ :=
  γ * (((1 - c * z.1) ^ 2 + 3) /
    (z.2 ^ 2 * (2 - c * z.2) * (z.2 - z.1) * (2 - c * z.1 - c * z.2)))

private theorem normalizedOuter_pointwise_floor {γ c u v : ℝ}
    (hγ : 0 ≤ γ) (hc : c ∈ Icc 0 1) (hu : 0 < u) (huv : u < v) (hv : v ≤ 1) :
    3 * γ / (4 * v ^ 2 * (v - u)) ≤ normalizedOuter γ c (u, v) := by
  have hgap := sub_pos.mpr huv
  have hvPos := hu.trans huv
  have hcu₀ := mul_nonneg hc.1 hu.le
  have hcv₀ := mul_nonneg hc.1 (hu.trans huv).le
  have hcu := (mul_le_of_le_one_left hu.le hc.2).trans_lt (huv.trans_le hv)
  have hcv := (mul_le_of_le_one_left (hu.trans huv).le hc.2).trans hv
  have hleft : 0 < 2 - c * v := by linarith
  have hright : 0 < 2 - c * u - c * v := by linarith
  have hDen : v ^ 2 * (2 - c * v) * (v - u) * (2 - c * u - c * v) ≤
      4 * v ^ 2 * (v - u) := by
    calc
      _ ≤ v ^ 2 * 2 * (v - u) * 2 := by
        have hleft' : 2 - c * v ≤ 2 := by linarith
        have hright' : 2 - c * u - c * v ≤ 2 := by linarith
        gcongr
      _ = _ := by ring
  have hnum : 0 ≤ (1 - c * u) ^ 2 + 3 := by positivity
  rw [mul_comm 3 γ, mul_div_assoc]
  simp only [normalizedOuter]
  exact mul_le_mul_of_nonneg_left
    (div_le_div₀ (by positivity) (by linarith [sq_nonneg (1 - c * u)]) (by positivity) hDen) hγ

private theorem normalizedOuter_log_convex {γ c : ℝ} (hγ : 0 < γ) (hc : c ∈ Icc 0 1) :
    ConvexOn ℝ openUnitTriangle (fun z => Real.log (normalizedOuter γ c z) - 1 / 4 * euclideanSquare z) := by
  let u : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.fst
  let v : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.snd
  let const (k : ℝ) : (ℝ × ℝ) →ᵃ[ℝ] ℝ := AffineMap.const ℝ _ k
  have hu (z : ℝ × ℝ) (hz : z ∈ openUnitTriangle) : v z ∈ Ioc (0 : ℝ) 1 :=
    ⟨hz.1.trans hz.2.1, hz.2.2.le⟩
  have hgap (z : ℝ × ℝ) (hz : z ∈ openUnitTriangle) : (v - u) z ∈ Ioc (0 : ℝ) 1 := by
    change z.2 - z.1 ∈ Ioc (0 : ℝ) 1
    exact ⟨sub_pos.mpr hz.2.1, by linarith [hz.1, hz.2.2]⟩
  have hv₁ (z : ℝ × ℝ) (hz : z ∈ openUnitTriangle) : c * z.2 < 1 :=
    (mul_le_of_le_one_left (hz.1.trans hz.2.1).le hc.2).trans_lt hz.2.2
  have hu₁ (z : ℝ × ℝ) (hz : z ∈ openUnitTriangle) : c * z.1 < 1 :=
    (mul_le_of_le_one_left hz.1.le hc.2).trans_lt (hz.2.1.trans hz.2.2)
  have hleft (z : ℝ × ℝ) (hz : z ∈ openUnitTriangle) : 0 < (const 2 - c • v) z := by
    change 0 < 2 - c * z.2
    linarith [hv₁ z hz]
  have hright (z : ℝ × ℝ) (hz : z ∈ openUnitTriangle) : 0 < (const 2 - c • u - c • v) z := by
    change 0 < 2 - c * z.1 - c * z.2
    linarith [hu₁ z hz, hv₁ z hz]
  have base := D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.WeightedOuterResidual.neg_log_sub_square_convex
  have hcu := ConvexOn.smul (show (0 : ℝ) ≤ 2 by norm_num)
    ((base.comp_affineMap v).subset hu convex_openUnitTriangle)
  have hcg := (base.comp_affineMap (v - u)).subset hgap convex_openUnitTriangle
  have hq : ConvexOn ℝ (univ : Set ℝ) (fun t => t ^ 2) := Even.convexOn_pow (by decide)
  have hsq₁ := (hq.comp_affineMap ((2 : ℝ) • v - u)).subset (fun _ _ => mem_univ _) convex_openUnitTriangle
  have hsq₂ := (hq.comp_affineMap v).subset (fun _ _ => mem_univ _) convex_openUnitTriangle
  have hsq := ConvexOn.smul (show (0 : ℝ) ≤ 1 / 4 by norm_num) (hsq₁.add hsq₂)
  have hn := log_quad_affine_convex convex_openUnitTriangle (const 1 - c • u) (fun z hz => by
    change 1 - c * z.1 ∈ Icc (0 : ℝ) 1
    exact ⟨sub_nonneg.mpr (hu₁ z hz).le, sub_le_self _ (mul_nonneg hc.1 hz.1.le)⟩)
  have hl := neglog_affine_convex convex_openUnitTriangle (const 2 - c • v) hleft
  have hr := neglog_affine_convex convex_openUnitTriangle (const 2 - c • u - c • v) hright
  refine (((((hcu.add hcg).add hsq).add hn).add hl).add hr).add_const (Real.log γ) |>.congr ?_
  intro z hz
  have h1 : 0 < z.2 := hz.1.trans hz.2.1
  have h2 : 0 < 2 - c * z.2 := hleft z hz
  have h3 : 0 < z.2 - z.1 := (hgap z hz).1
  have h4 : 0 < 2 - c * z.1 - c * z.2 := hright z hz
  have hN : 0 < (1 - c * z.1) ^ 2 + 3 := by positivity
  change 2 * (-Real.log z.2 - z.2 ^ 2 / 2) +
        (-Real.log (z.2 - z.1) - (z.2 - z.1) ^ 2 / 2) +
        1 / 4 * ((2 * z.2 - z.1) ^ 2 + z.2 ^ 2) + Real.log ((1 - c * z.1) ^ 2 + 3) +
        (-Real.log (2 - c * z.2)) + (-Real.log (2 - c * z.1 - c * z.2)) + Real.log γ =
      Real.log (normalizedOuter γ c z) - 1 / 4 * (z.1 ^ 2 + z.2 ^ 2)
  unfold normalizedOuter
  rw [Real.log_mul hγ.ne' (div_pos hN (by positivity)).ne',
    Real.log_div hN.ne' (by positivity : 0 < z.2 ^ 2 * (2 - c * z.2) * (z.2 - z.1) *
      (2 - c * z.1 - c * z.2)).ne',
    Real.log_mul (by positivity) h4.ne', Real.log_mul (by positivity) h3.ne',
    Real.log_mul (by positivity) h2.ne', Real.log_pow]
  ring

private def extendedOuterTriangle : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ z.1 < z.2 ∧ z.2 ≤ 1}

private def outerDomain : Set (ℝ × (ℝ × ℝ)) :=
  {p | 0 < p.2.2 ∧ 0 < p.2.2 - p.2.1 ∧
    0 < 2 - p.1 * p.2.2 ∧ 0 < 2 - p.1 * p.2.1 - p.1 * p.2.2}

private theorem outerDomain_open : IsOpen outerDomain := by
  unfold outerDomain
  refine (isOpen_lt continuous_const continuous_snd.snd).inter ?_
  refine (isOpen_lt continuous_const (continuous_snd.snd.sub continuous_snd.fst)).inter ?_
  exact (isOpen_lt continuous_const (by fun_prop : Continuous (fun p : ℝ × (ℝ × ℝ) =>
    2 - p.1 * p.2.2))).inter (isOpen_lt continuous_const (by fun_prop :
      Continuous (fun p : ℝ × (ℝ × ℝ) => 2 - p.1 * p.2.1 - p.1 * p.2.2)))

private theorem extendedTriangle_mem_outerDomain {c : ℝ} (hc : c ∈ Icc 0 1)
    {z : ℝ × ℝ} (hz : z ∈ extendedOuterTriangle) : (c, z) ∈ outerDomain := by
  have hv := hz.1.trans_lt hz.2.1
  have hcv := (mul_le_of_le_one_left hv.le hc.2).trans hz.2.2
  have hcu := (mul_le_of_le_one_left hz.1 hc.2).trans_lt (hz.2.1.trans_le hz.2.2)
  exact ⟨hv, sub_pos.mpr hz.2.1, by linarith, by linarith⟩

private theorem normalizedOuter_smoothOn (γ : ℝ) :
    ContDiffOn ℝ 2 (fun p : ℝ × (ℝ × ℝ) => normalizedOuter γ p.1 p.2) outerDomain := by
  rintro ⟨c,z⟩ hz
  have hz' : 0 < z.2 ∧ 0 < z.2 - z.1 ∧ 0 < 2 - c * z.2 ∧ 0 < 2 - c * z.1 - c * z.2 := hz
  obtain ⟨hv,hg,hl,hr⟩ := hz'
  apply ContDiffAt.contDiffWithinAt
  simp only [normalizedOuter]
  fun_prop (disch := positivity)

private theorem outerHessian_continuousAt {γ c : ℝ} {z d : ℝ × ℝ}
    (h : (c, z) ∈ outerDomain) :
    ContinuousAt (fun p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) =>
      lineHessian (normalizedOuter γ p.1) p.2.1 p.2.2) (c, z, d) := by
  let f := fun p : ℝ × (ℝ × ℝ) => normalizedOuter γ p.1 p.2
  let shuffle := fun p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => ((p.1, p.2.1), p.2.2)
  have hSmooth := normalizedOuter_smoothOn γ
  have hJoint := directionalHessian_continuousAt
    (p := ((c, z), d)) ((hSmooth (c, z) h).contDiffAt (outerDomain_open.mem_nhds h))
  have hshuffle : Continuous shuffle := by dsimp [shuffle]; fun_prop
  refine (hJoint.comp (x := (c,z,d)) hshuffle.continuousAt).congr ?_
  have hEvent : ∀ᶠ p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) in 𝓝 (c, z, d), (p.1, p.2.1) ∈ outerDomain :=
    hshuffle.continuousAt.fst (outerDomain_open.mem_nhds h)
  filter_upwards [hEvent] with p hp
  exact (by simpa [lineHessian, shuffle, f, Prod.smul_mk] using
    (line_second_eq_second_frechet outerDomain_open hSmooth hp ((0 : ℝ), p.2.2)).symm)

private theorem le_on_extended_outer_triangle {f g : (ℝ × ℝ) → ℝ} {z : ℝ × ℝ}
    (hz : z ∈ extendedOuterTriangle) (hf : ContinuousAt f z) (hg : ContinuousAt g z)
    (h : ∀ y ∈ openUnitTriangle, f y ≤ g y) : f z ≤ g z := by
  let q : ℝ × ℝ := (1 / 3, 2 / 3)
  let line := fun t : ℝ => (1 - t) • z + t • q
  have hCont : Continuous line := by dsimp [line]; fun_prop
  have hLim : Tendsto line (𝓝[>] 0) (𝓝 z) := by
    simpa [line] using (hCont.continuousAt (x := (0 : ℝ))).mono_left nhdsWithin_le_nhds
  apply le_of_tendsto_of_tendsto (hf.tendsto.comp hLim) (hg.tendsto.comp hLim)
  have hlt : ∀ᶠ t : ℝ in 𝓝[>] 0, t < 1 :=
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hlt] with t ht ht₁
  apply h
  change 0 < (1 - t) * z.1 + t * (1 / 3) ∧
    (1 - t) * z.1 + t * (1 / 3) < (1 - t) * z.2 + t * (2 / 3) ∧
    (1 - t) * z.2 + t * (2 / 3) < 1
  have htPos : 0 < t := ht
  have hT := sub_pos.mpr ht₁
  refine ⟨add_pos_of_nonneg_of_pos (mul_nonneg hT.le hz.1) (by positivity), ?_, ?_⟩
  · exact add_lt_add (mul_lt_mul_of_pos_left hz.2.1 hT)
      (mul_lt_mul_of_pos_left (by norm_num) ht)
  · linarith only [mul_le_mul_of_nonneg_left hz.2.2 hT.le, htPos]

private theorem normalizedOuter_hessian_floor {γ c : ℝ} (hγ : 0 < γ) (hc : c ∈ Icc 0 1)
    {z : ℝ × ℝ} (hz : z ∈ openUnitTriangle) (d : ℝ × ℝ) :
    3 * γ * euclideanSquare d / (8 * z.2 ^ 2 * (z.2 - z.1)) ≤
      lineHessian (normalizedOuter γ c) z d := by
  have hPos (p : ℝ × ℝ) (hp : p ∈ openUnitTriangle) : 0 < normalizedOuter γ c p := by
    have hv := hp.1.trans hp.2.1
    have hgap := sub_pos.mpr hp.2.1
    exact (by positivity : 0 < 3 * γ / (4 * p.2 ^ 2 * (p.2 - p.1))).trans_le
      (normalizedOuter_pointwise_floor hγ.le hc hp.1 hp.2.1 hp.2.2.le)
  have hSmooth : ContDiffOn ℝ 2 (normalizedOuter γ c) openUnitTriangle :=
    fun p hp =>
      have hp' := extendedTriangle_mem_outerDomain hc ⟨hp.1.le, hp.2.1, hp.2.2.le⟩
      have hSmooth : ContDiffOn ℝ 2 (normalizedOuter γ c)
          ((fun z : ℝ × ℝ => (c, z)) ⁻¹' outerDomain) :=
        (normalizedOuter_smoothOn γ).comp (contDiff_const.prodMk contDiff_id).contDiffOn
          (fun _ hz => hz)
      (hSmooth p hp').mono (fun _ hy =>
        extendedTriangle_mem_outerDomain hc ⟨hy.1.le, hy.2.1, hy.2.2.le⟩)
  refine le_trans ?_ (lineHessian_exp_log_floor isOpen_openUnitTriangle hSmooth hPos
    (normalizedOuter_log_convex hγ hc) hz d)
  have hFloor := normalizedOuter_pointwise_floor hγ.le hc hz.1 hz.2.1 hz.2.2.le
  have hSquare : 0 ≤ euclideanSquare d := by unfold euclideanSquare; positivity
  calc
    _ = (2 * (1 / 4) * euclideanSquare d) * (3 * γ / (4 * z.2 ^ 2 * (z.2 - z.1))) := by
      field_simp [(hz.1.trans hz.2.1).ne', (sub_pos.mpr hz.2.1).ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hFloor (by positivity)


private theorem normalizedOuter_hessian_floor_extended {γ c : ℝ}
    (hγ : 0 < γ) (hc : c ∈ Icc 0 1) {z : ℝ × ℝ} (hz : z ∈ extendedOuterTriangle)
    (d : ℝ × ℝ) :
    3 * γ * euclideanSquare d / (8 * z.2 ^ 2 * (z.2 - z.1)) ≤
      lineHessian (normalizedOuter γ c) z d := by
  have hv := hz.1.trans_lt hz.2.1
  have hg := sub_pos.mpr hz.2.1
  have hFloor : ContinuousAt (fun z : ℝ × ℝ =>
      3 * γ * euclideanSquare d / (8 * z.2 ^ 2 * (z.2 - z.1))) z := by
    fun_prop (disch := positivity)
  have hMap : ContinuousAt (fun y : ℝ × ℝ => (c, y, d)) z := by fun_prop
  have hComp := (outerHessian_continuousAt (γ := γ) (d := d)
    (extendedTriangle_mem_outerDomain hc hz)).comp (x := z) hMap
  have hHessian : ContinuousAt (fun y => lineHessian (normalizedOuter γ c) y d) z := hComp
  exact le_on_extended_outer_triangle hz hFloor hHessian
    (fun _ hy => normalizedOuter_hessian_floor hγ hc hy d)

private def outerQuadratic (g : ℝ) (h : ℝ × ℝ) : ℝ :=
  6 * h.2 ^ 2 / g + 4 * h.2 * (h.2 - h.1) / g ^ 2 + 2 * (h.2 - h.1) ^ 2 / g ^ 3

private def unitDirections : Set (ℝ × ℝ) := {h | h.1 ^ 2 + h.2 ^ 2 = 1}

private theorem outerQuadratic_gap_difference {g : ℝ} (hg : 0 < g) (h : ℝ × ℝ) :
    outerQuadratic g h - outerQuadratic 1 h =
      ((1 - g) / g ^ 3) *
        (6 * (g * h.2 + (1 + g) * (h.2 - h.1) / 3) ^ 2 +
          (2 / 3) * (2 + g + 2 * g ^ 2) * (h.2 - h.1) ^ 2) := by
  unfold outerQuadratic
  field_simp [hg.ne']
  ring

private theorem outerQuadratic_gap {g : ℝ} (hg : 0 < g) (hg₁ : g ≤ 1) (h : ℝ × ℝ) :
    outerQuadratic 1 h ≤ outerQuadratic g h := by
  apply sub_nonneg.mp
  rw [outerQuadratic_gap_difference hg]
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr hg₁) (by positivity)) (by positivity)

private theorem outerQuadratic_gap_strict {g : ℝ} (hg : 0 < g) (hg₁ : g < 1)
    (h : ℝ × ℝ) (hh : h ∈ unitDirections) : outerQuadratic 1 h < outerQuadratic g h := by
  apply sub_pos.mp
  rw [outerQuadratic_gap_difference hg]
  apply mul_pos (div_pos (sub_pos.mpr hg₁) (by positivity))
  by_cases hb : h.2 = h.1
  · change h.1 ^ 2 + h.2 ^ 2 = 1 at hh
    have ha : h.2 ≠ 0 := by
      intro hz
      rw [← hb, hz] at hh
      norm_num at hh
    simp only [sub_eq_zero.mpr hb, mul_zero, zero_div, add_zero, zero_pow (by decide : 2 ≠ 0)]
    exact mul_pos (by norm_num) (sq_pos_of_ne_zero (mul_ne_zero hg.ne' ha))
  · have hB := sq_pos_of_ne_zero (sub_ne_zero.mpr hb)
    positivity

private theorem outerQuadratic_min :
    IsLeast (outerQuadratic 1 '' unitDirections) (7 - Real.sqrt 41) := by
  let m := (7 : ℝ) - Real.sqrt 41
  let a := 2 - m
  have hS := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 41)
  have hS₀ := Real.sqrt_nonneg (41 : ℝ)
  have ha : 0 < a := by dsimp [a, m]; nlinarith only [hS, hS₀, sq_nonneg (Real.sqrt 41 - 5)]
  have hm : 0 < m := by dsimp [m]; nlinarith only [hS, hS₀, sq_nonneg (Real.sqrt 41 - 7)]
  have hProd : a * (12 - m) = 16 := by dsimp [a, m]; nlinarith only [hS]
  have hSq (h : ℝ × ℝ) :
      outerQuadratic 1 h - m * (h.1 ^ 2 + h.2 ^ 2) = (a * h.1 - 4 * h.2) ^ 2 / a := by
    apply (eq_div_iff ha.ne').2
    unfold outerQuadratic
    simp only [one_pow, div_one]
    have hId : (6 * h.2 ^ 2 + 4 * h.2 * (h.2 - h.1) + 2 * (h.2 - h.1) ^ 2 -
        m * (h.1 ^ 2 + h.2 ^ 2)) * a =
        (a * h.1 - 4 * h.2) ^ 2 + (a * (12 - m) - 16) * h.2 ^ 2 := by
      dsimp [a]
      ring
    rw [hId, hProd, sub_self, zero_mul, add_zero]
  let R := Real.sqrt (16 + a ^ 2)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR₂ : R ^ 2 = 16 + a ^ 2 := Real.sq_sqrt (by positivity)
  let h : ℝ × ℝ := (4 / R, a / R)
  have hUnit : h ∈ unitDirections := by
    change (4 / R) ^ 2 + (a / R) ^ 2 = 1
    field_simp [hR.ne']
    nlinarith only [hR₂]
  have hLin : a * h.1 - 4 * h.2 = 0 := by
    dsimp [h]
    ring
  change IsLeast (outerQuadratic 1 '' unitDirections) m
  refine ⟨⟨h, hUnit, ?_⟩, ?_⟩
  · have he := hSq h
    change h.1 ^ 2 + h.2 ^ 2 = 1 at hUnit
    rw [hUnit, mul_one, hLin, zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] at he
    exact sub_eq_zero.mp he
  · rintro _ ⟨h', hh', rfl⟩
    have he := hSq h'
    change h'.1 ^ 2 + h'.2 ^ 2 = 1 at hh'
    rw [hh', mul_one] at he
    exact sub_nonneg.mp (he ▸ (by positivity : 0 ≤ (a * h'.1 - 4 * h'.2) ^ 2 / a))

private theorem affine_inv_deriv (a x t : ℝ) (h : a + t * x ≠ 0) :
    HasDerivAt (fun t => (a + t * x)⁻¹) (-x * ((a + t * x)⁻¹) ^ 2) t := by
  have hA : HasDerivAt (fun t => a + t * x) x t := by
    simpa using ((hasDerivAt_id t).mul_const x).const_add a
  convert hA.inv h using 1
  simp [div_eq_mul_inv, inv_pow]

private theorem reciprocal_product_line_hessian {u g : ℝ} (hu : 0 < u) (hg : 0 < g) (x η : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => ((u + t * x)⁻¹) ^ 2 * (g + t * η)⁻¹) 0 =
      6 * x ^ 2 / (u ^ 4 * g) + 4 * x * η / (u ^ 3 * g ^ 2) +
        2 * η ^ 2 / (u ^ 2 * g ^ 3) := by
  let f := fun t : ℝ => (u + t * x)⁻¹
  let h := fun t : ℝ => (g + t * η)⁻¹
  have hFirst : deriv (fun t => (f t) ^ 2 * h t) =ᶠ[𝓝 0]
      (fun t => - (2 * x) * (f t) ^ 3 * h t - η * (f t) ^ 2 * (h t) ^ 2) := by
    have hA : ∀ᶠ t : ℝ in 𝓝 0, u + t * x ≠ 0 :=
      (show ContinuousAt (fun t : ℝ => u + t * x) 0 by fun_prop).eventually_ne
        (by simpa using hu.ne')
    have hB : ∀ᶠ t : ℝ in 𝓝 0, g + t * η ≠ 0 :=
      (show ContinuousAt (fun t : ℝ => g + t * η) 0 by fun_prop).eventually_ne
        (by simpa using hg.ne')
    filter_upwards [hA,hB] with t hAt hBt
    have hf := affine_inv_deriv u x t hAt
    have hh := affine_inv_deriv g η t hBt
    have hEq := (hf.pow 2 |>.mul hh).deriv
    change deriv (fun t => (f t) ^ 2 * h t) t = _ at hEq
    rw [hEq]
    change 2 * (f t) ^ (2 - 1 : ℕ) * (-x * (f t) ^ 2) * h t +
      (f t) ^ 2 * (-η * (h t) ^ 2) =
        -(2 * x) * (f t) ^ 3 * h t - η * (f t) ^ 2 * (h t) ^ 2
    norm_num
    ring
  have hf := affine_inv_deriv u x 0 (by simpa using hu.ne')
  have hh := affine_inv_deriv g η 0 (by simpa using hg.ne')
  have hEq := (((hf.pow 3).const_mul (-(2 * x))).mul hh |>.sub
    ((((hf.pow 2).const_mul η)).mul (hh.pow 2))).deriv
  change deriv (fun t => -(2 * x) * (f t) ^ 3 * h t - η * (f t) ^ 2 * (h t) ^ 2) 0 = _ at hEq
  change iteratedDeriv 2 (fun t => (f t) ^ 2 * h t) 0 = _
  rw [iteratedDeriv_succ (n := 1), iteratedDeriv_one, hFirst.deriv_eq, hEq]
  simp only [zero_mul, add_zero]
  norm_num
  field_simp [hu.ne', hg.ne']
  ring


private theorem outerHessian_at_gap {u v : ℝ} (hv : 0 < v) (huv : u < v) (h : ℝ × ℝ) :
    lineHessian (limitingCost 0 0 1) (u, v) h =
      (v ^ 5)⁻¹ * outerQuadratic ((v - u) / v) h := by
  let g := v - u
  have hg : 0 < g := sub_pos.mpr huv
  have hFunc : (fun t : ℝ => limitingCost 0 0 1 (t • h + (u, v))) =
      fun t => ((v + t * h.2)⁻¹) ^ 2 * (g + t * (h.2 - h.1))⁻¹ := by
    funext t
    unfold limitingCost
    change 0 * _ + 0 / _ + 1 / ((t * h.2 + v) ^ 2 * ((t * h.2 + v) - (t * h.1 + u))) = _
    have hGap : (t * h.2 + v) - (t * h.1 + u) = g + t * (h.2 - h.1) := by
      dsimp [g]
      ring
    rw [zero_mul, zero_div, zero_add, zero_add, hGap, one_div, mul_inv, ← inv_pow, add_comm (t * h.2)]
  unfold lineHessian
  rw [hFunc, reciprocal_product_line_hessian hv hg]
  unfold outerQuadratic
  field_simp [hv.ne', hg.ne']
  ring

private theorem outerHessian_boundary_min {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv₁ : v ≤ 1)
    (h : ℝ × ℝ) (hh : h ∈ unitDirections) :
    7 - Real.sqrt 41 ≤ lineHessian (limitingCost 0 0 1) (u, v) h := by
  have hv := hu.trans_lt huv
  have hg : 0 < (v - u) / v := div_pos (sub_pos.mpr huv) hv
  have hg₁ : (v - u) / v ≤ 1 := (div_le_one hv).mpr (sub_le_self v hu)
  have hPos : 0 ≤ (7 : ℝ) - Real.sqrt 41 := by
    have hS := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 41)
    have hS₀ := Real.sqrt_nonneg (41 : ℝ)
    nlinarith only [hS, hS₀, sq_nonneg (Real.sqrt 41 - 7)]
  have h1 := outerQuadratic_min.2 ⟨h, hh, rfl⟩
  have hEdge := h1.trans (outerQuadratic_gap hg hg₁ h)
  have hV : 1 ≤ (v ^ 5)⁻¹ := (one_le_inv₀ (pow_pos hv 5)).mpr (pow_le_one₀ hv.le hv₁)
  rw [outerHessian_at_gap hv huv]
  exact hEdge.trans (by simpa only [one_mul] using mul_le_mul_of_nonneg_right hV (hPos.trans hEdge))

private theorem outerHessian_boundary_attained :
    ∃ h ∈ unitDirections, lineHessian (limitingCost 0 0 1) (0, 1) h = 7 - Real.sqrt 41 := by
  obtain ⟨h, hh, he⟩ := outerQuadratic_min.1
  refine ⟨h, hh, ?_⟩
  rw [outerHessian_at_gap (by norm_num) (by norm_num)]
  norm_num
  exact he

private theorem strict_of_gap_or_depth {u v : ℝ} (hu : 0 ≤ u) (huv : u < v) (hv₁ : v ≤ 1)
    (hz : (u, v) ≠ (0, 1)) (h : ℝ × ℝ) (hh : h ∈ unitDirections) :
    7 - Real.sqrt 41 < lineHessian (limitingCost 0 0 1) (u, v) h := by
  have hv := hu.trans_lt huv
  have hg : 0 < (v - u) / v := div_pos (sub_pos.mpr huv) hv
  have hg₁ : (v - u) / v ≤ 1 := (div_le_one hv).mpr (sub_le_self v hu)
  have hPos : 0 < (7 : ℝ) - Real.sqrt 41 := by
    have hS := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 41)
    have hS₀ := Real.sqrt_nonneg (41 : ℝ)
    nlinarith only [hS, hS₀, sq_nonneg (Real.sqrt 41 - 7)]
  have hQuad := outerQuadratic_min.2 ⟨h, hh, rfl⟩
  have hEdge := hQuad.trans (outerQuadratic_gap hg hg₁ h)
  have hV : 1 ≤ (v ^ 5)⁻¹ := (one_le_inv₀ (pow_pos hv 5)).mpr (pow_le_one₀ hv.le hv₁)
  rw [outerHessian_at_gap hv huv]
  rcases eq_or_lt_of_le hu with hZero | hInner
  · have hv' : v < 1 := hv₁.lt_of_ne (fun he => hz (Prod.ext hZero.symm he))
    have hV' : 1 < (v ^ 5)⁻¹ := (one_lt_inv₀ (pow_pos hv 5)).mpr
      (pow_lt_one₀ hv.le hv' (by decide))
    exact hEdge.trans_lt (by
      simpa only [one_mul] using mul_lt_mul_of_pos_right hV' (hPos.trans_le hEdge))
  · have hg' : (v - u) / v < 1 := (div_lt_one hv).mpr (sub_lt_self v hInner)
    have hGap := hQuad.trans_lt (outerQuadratic_gap_strict hg hg' h hh)
    exact hGap.trans_le (by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hV (hPos.le.trans hEdge))

private def extendedDirections : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {p | p.1 ∈ extendedOuterTriangle ∧ p.2 ∈ unitDirections}

private def outerCompactDirections (δ : ℝ) : Set ((ℝ × ℝ) × (ℝ × ℝ)) :=
  {p | 0 ≤ p.1.1 ∧ δ ≤ p.1.2 - p.1.1 ∧ p.1.2 ≤ 1 ∧ p.2 ∈ unitDirections}

private theorem outerCompactDirections_subset {δ : ℝ} (hδ : 0 < δ) :
    outerCompactDirections δ ⊆ extendedDirections := by
  rintro p ⟨hu, hg, hv, hd⟩
  exact ⟨⟨hu, sub_pos.mp (hδ.trans_le hg), hv⟩, hd⟩

private theorem outerCompactDirections_compact {δ : ℝ} (hδ : 0 < δ) :
    IsCompact (outerCompactDirections δ) := by
  let X := (ℝ × ℝ) × (ℝ × ℝ)
  have hClosed : IsClosed (outerCompactDirections δ) :=
    (isClosed_le continuous_const (by fun_prop : Continuous (fun p : X => p.1.1))).inter
      ((isClosed_le continuous_const (by fun_prop : Continuous (fun p : X => p.1.2 - p.1.1))).inter
        ((isClosed_le (by fun_prop : Continuous (fun p : X => p.1.2)) continuous_const).inter
          (isClosed_eq (by fun_prop : Continuous (fun p : X => p.2.1 ^ 2 + p.2.2 ^ 2))
            continuous_const)))
  let box : Set X := (Icc 0 1 ×ˢ Icc 0 1) ×ˢ (Icc (-1) 1 ×ˢ Icc (-1) 1)
  have hBox : IsCompact box := (isCompact_Icc.prod isCompact_Icc).prod
    (isCompact_Icc.prod isCompact_Icc)
  apply hBox.of_isClosed_subset hClosed
  intro p hp
  obtain ⟨⟨hu, huv, hv⟩, hd⟩ := outerCompactDirections_subset hδ hp
  change p.2.1 ^ 2 + p.2.2 ^ 2 = 1 at hd
  exact ⟨⟨⟨hu, huv.le.trans hv⟩, ⟨hu.trans huv.le, hv⟩⟩,
    ⟨abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg p.2.2]) zero_le_one,
      abs_le_of_sq_le_sq' (by nlinarith [sq_nonneg p.2.1]) zero_le_one⟩⟩

private def outerHessian (γ c : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ :=
  lineHessian (normalizedOuter γ c) p.1 p.2

private theorem outerHessian_joint {γ : ℝ} :
    ContinuousOn (fun p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => outerHessian γ p.1 p.2)
      (Icc 0 1 ×ˢ extendedDirections) := by
  intro p hp
  exact (outerHessian_continuousAt
    (extendedTriangle_mem_outerDomain hp.1 hp.2.1)).continuousWithinAt

private theorem outerHessian_localization {γ : ℝ} (hγ : 0 < γ) :
    ∃ δ > 0, (outerCompactDirections δ).Nonempty ∧
      ∀ c ∈ Icc (0 : ℝ) 1,
        IsLeast (outerHessian γ c '' extendedDirections)
          (sInf (outerHessian γ c '' outerCompactDirections δ)) := by
  let p₀ : (ℝ × ℝ) × (ℝ × ℝ) := ((0, 1), (1, 0))
  have hp₀ : p₀ ∈ outerCompactDirections 1 := by
    change (0 : ℝ) ≤ 0 ∧ (1 : ℝ) ≤ 1 - 0 ∧ (1 : ℝ) ≤ 1 ∧ (1 : ℝ)^2 + 0^2 = 1
    norm_num
  have hp₀E := outerCompactDirections_subset zero_lt_one hp₀
  have hTrial : ContinuousOn (fun c => outerHessian γ c p₀) (Icc 0 1) := by
    intro c hc
    have hMap : ContinuousAt (fun r : ℝ => (r, p₀)) c := by fun_prop
    exact ((outerHessian_continuousAt (γ := γ) (d := p₀.2)
      (extendedTriangle_mem_outerDomain hc hp₀E.1)).comp (x := c) hMap).continuousWithinAt
  obtain ⟨c₀, hc₀, hUpper⟩ := isCompact_Icc.exists_isMaxOn
    (nonempty_Icc.mpr (show (0 : ℝ) ≤ 1 by norm_num)) hTrial
  let A := max 1 (outerHessian γ c₀ p₀)
  have hA : 0 < A := zero_lt_one.trans_le (le_max_left ..)
  let δ := min 1 (3 * γ / (8 * A))
  have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
  have hpδ : p₀ ∈ outerCompactDirections δ :=
    ⟨hp₀.1, (min_le_left ..).trans hp₀.2.1, hp₀.2.2⟩
  refine ⟨δ, hδ, ⟨p₀, hpδ⟩, ?_⟩
  intro c hc
  have hCont : ContinuousOn (outerHessian γ c) (outerCompactDirections δ) := by
    intro p hp
    have hMap : ContinuousAt (fun q => (c, q)) p := by fun_prop
    exact ((outerHessian_continuousAt (γ := γ) (d := p.2)
      (extendedTriangle_mem_outerDomain hc
        (outerCompactDirections_subset hδ hp).1)).comp (x := p) hMap).continuousWithinAt
  obtain ⟨p, hp, hVal, hMin⟩ := (outerCompactDirections_compact hδ).exists_sInf_image_eq_and_le
    ⟨p₀, hpδ⟩ hCont
  rw [hVal]
  refine ⟨⟨p, outerCompactDirections_subset hδ hp, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  by_cases hqδ : δ ≤ q.1.2 - q.1.1
  · exact hMin q ⟨hq.1.1, hqδ, hq.1.2.2, hq.2⟩
  have hBound : outerHessian γ c p ≤ A :=
    (hMin p₀ hpδ).trans ((hUpper hc).trans (le_max_right ..))
  have hvPos := hq.1.1.trans_lt hq.1.2.1
  have hgap := sub_pos.mpr hq.1.2.1
  have hprod : q.1.2 ^ 2 * (q.1.2 - q.1.1) ≤ δ :=
    (mul_le_of_le_one_left hgap.le (pow_le_one₀ hvPos.le hq.1.2.2)).trans (le_of_not_ge hqδ)
  have hFloor := normalizedOuter_hessian_floor_extended hγ hc hq.1 q.2
  have hUnit : euclideanSquare q.2 = 1 := hq.2
  rw [hUnit, mul_one] at hFloor
  have hCut : A ≤ 3 * γ / (8 * q.1.2 ^ 2 * (q.1.2 - q.1.1)) := by
    apply (le_div_iff₀ (by positivity)).mpr
    have hδA : δ * (8 * A) ≤ 3 * γ := (le_div_iff₀ (by positivity)).mp (min_le_right ..)
    nlinarith only [hδA, mul_le_mul_of_nonneg_right hprod (show 0 ≤ 8 * A by positivity)]
  exact hBound.trans (hCut.trans hFloor)

private def optimalOuterHessian (γ c : ℝ) : ℝ :=
  sInf (outerHessian γ c '' extendedDirections)

private theorem optimalOuterHessian_isLeast {γ c : ℝ} (hγ : 0 < γ) (hc : c ∈ Icc 0 1) :
    IsLeast (outerHessian γ c '' extendedDirections) (optimalOuterHessian γ c) := by
  obtain ⟨_, _, _, h⟩ := outerHessian_localization hγ
  have hMin := h c hc
  rw [optimalOuterHessian, hMin.csInf_eq]
  exact hMin

private theorem optimalOuterHessian_tendsto {γ : ℝ} (hγ : 0 < γ) :
    Tendsto (optimalOuterHessian γ) (𝓝[>] 0) (𝓝 (optimalOuterHessian γ 0)) := by
  obtain ⟨δ, hδ, _, hLoc⟩ := outerHessian_localization hγ
  have hCont : ContinuousOn
      (fun p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => outerHessian γ p.1 p.2)
      (Icc 0 1 ×ˢ outerCompactDirections δ) :=
    outerHessian_joint.mono (prod_mono_right (outerCompactDirections_subset hδ))
  have hLocEq (c : ℝ) (hc : c ∈ Icc 0 1) :
      optimalOuterHessian γ c = sInf (outerHessian γ c '' outerCompactDirections δ) :=
    (hLoc c hc).csInf_eq
  have hNear : ∀ᶠ c : ℝ in 𝓝[>] 0, c ∈ Icc 0 1 := by
    have hUpper : ∀ᶠ c : ℝ in 𝓝[>] 0, c ≤ 1 :=
      nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hUpper] with c hc hc₁
    exact ⟨hc.le, hc₁⟩
  let clip := Set.projIcc (0 : ℝ) 1 zero_le_one
  let hessian (c : ℝ) (p : outerCompactDirections δ) := outerHessian γ (clip c) p
  have hFamily : Continuous (Function.uncurry hessian) := by
    let lift : (ℝ × outerCompactDirections δ) → ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) :=
      fun p => (clip p.1, p.2)
    have hLift : Continuous lift := by
      dsimp [lift, clip]
      fun_prop
    have hRange : ∀ p, lift p ∈ Icc 0 1 ×ˢ outerCompactDirections δ :=
      fun p => ⟨(clip p.1).property, p.2.property⟩
    change Continuous ((fun p : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) => outerHessian γ p.1 p.2) ∘ lift)
    exact hCont.comp_continuous hLift hRange
  let _ : CompactSpace (outerCompactDirections δ) :=
    isCompact_iff_compactSpace.mp (outerCompactDirections_compact hδ)
  have hMinimum := isCompact_univ.continuous_sInf (f := hessian) hFamily
  have hImage {c : ℝ} (hc : c ∈ Icc 0 1) :
      hessian c '' univ = outerHessian γ c '' outerCompactDirections δ := by
    ext m
    constructor
    · rintro ⟨p, -, rfl⟩
      exact ⟨p, p.property, by simp [hessian, clip, projIcc_of_mem _ hc]⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, mem_univ _, by simp [hessian, clip, projIcc_of_mem _ hc]⟩
  have hAgree {c : ℝ} (hc : c ∈ Icc 0 1) :
      sInf (hessian c '' univ) = optimalOuterHessian γ c := by
    rw [hImage hc, hLocEq c hc]
  rw [← hAgree ⟨le_rfl, zero_le_one⟩]
  exact ((hMinimum.tendsto 0).mono_left nhdsWithin_le_nhds).congr'
    (hNear.mono fun _ hc => hAgree hc)

private theorem normalizeCost_pureOuter (γ c : ℝ) :
    normalizeCost 0 0 γ c = normalizedOuter γ c := by
  funext z
  simp [normalizeCost, normalizedOuter]

private def optimalPhysicalModulus (γ c : ℝ) : ℝ :=
  sSup {m | ConvexOn ℝ (depthTriangle c)
    (fun z => transformedCost 0 0 γ z - m / 2 * euclideanSquare z)}

private theorem outerHessian_zero (γ : ℝ) (p : (ℝ × ℝ) × (ℝ × ℝ)) :
    outerHessian γ 0 p = γ * lineHessian (limitingCost 0 0 1) p.1 p.2 := by
  have hCost (z : ℝ × ℝ) : normalizedOuter γ 0 z = γ * limitingCost 0 0 1 z := by
    norm_num only [normalizedOuter, limitingCost, zero_mul, sub_zero, zero_div, zero_add,
      one_pow, one_mul]
    rw [show z.2 ^ 2 * (2 : ℝ) * (z.2 - z.1) * 2 =
      4 * (z.2 ^ 2 * (z.2 - z.1)) by ring]
    congr 1
    simpa only [mul_one] using
      (mul_div_mul_left (1 : ℝ) (z.2 ^ 2 * (z.2 - z.1)) (by norm_num : (4 : ℝ) ≠ 0))
  unfold outerHessian lineHessian
  simp_rw [hCost]
  exact iteratedDeriv_const_mul_field γ _

private theorem optimalOuterHessian_zero {γ : ℝ} (hγ : 0 < γ) :
    optimalOuterHessian γ 0 = γ * (7 - Real.sqrt 41) := by
  obtain ⟨d, hd, hEq⟩ := outerHessian_boundary_attained
  have hEdge : ((0, 1), d) ∈ extendedDirections :=
    ⟨by norm_num [extendedOuterTriangle], hd⟩
  have hMin : IsLeast (outerHessian γ 0 '' extendedDirections) (γ * (7 - Real.sqrt 41)) := by
    refine ⟨⟨((0, 1), d), hEdge, by rw [outerHessian_zero, hEq]⟩, ?_⟩
    rintro _ ⟨p, hp, rfl⟩
    rw [outerHessian_zero]
    exact mul_le_mul_of_nonneg_left
      (outerHessian_boundary_min hp.1.1 hp.1.2.1 hp.1.2.2 p.2 hp.2) hγ.le
  exact hMin.csInf_eq

private theorem optimalPhysicalModulus_mul_pureOuter {γ c : ℝ}
    (hγ : 0 < γ) (hc : c ∈ Ioc 0 1) :
    c ^ 5 * optimalPhysicalModulus γ c = optimalOuterHessian γ c := by
  let m := optimalOuterHessian γ c
  have hc' : c ∈ Icc 0 1 := ⟨hc.1.le, hc.2⟩
  have hPow : 0 < c ^ 5 := pow_pos hc.1 _
  have hMin := optimalOuterHessian_isLeast hγ hc'
  have hLower (p : (ℝ × ℝ) × (ℝ × ℝ)) (hp : p ∈ cappedUnitDirections) :
      m ≤ lineHessian (normalizedOuter γ c) p.1 p.2 := by
    exact hMin.2 ⟨p, ⟨⟨hp.1.1.le, hp.1.2⟩, hp.2⟩, rfl⟩
  have hm := normalized_convex_of_hessian_lower (α := 0) (β := 0) hc' (by
    rw [normalizeCost_pureOuter]
    exact hLower)
  have hNorm : c ^ 5 * (m / c ^ 5) = m := by field_simp [hc.1.ne']
  have hMax : IsGreatest {k | ConvexOn ℝ (depthTriangle c)
      (fun z => transformedCost 0 0 γ z - k / 2 * euclideanSquare z)} (m / c ^ 5) := by
    constructor
    · apply (normalize_modulus_iff hc).mpr
      rwa [hNorm]
    · intro k hk
      have hBound := hessian_lower_of_normalized_convex hc' ((normalize_modulus_iff hc).mp hk)
      rw [normalizeCost_pureOuter] at hBound
      obtain ⟨p, hp, hpEq⟩ := hMin.1
      have hp' : c ^ 5 * k ≤ outerHessian γ c p := by
        have hCont : ContinuousAt (fun z => lineHessian (normalizedOuter γ c) z p.2) p.1 :=
          show ContinuousAt ((fun q : ℝ × ((ℝ × ℝ) × (ℝ × ℝ)) =>
            outerHessian γ q.1 q.2) ∘ (fun z : ℝ × ℝ => (c, z, p.2))) p.1 from
              (outerHessian_continuousAt (γ := γ) (d := p.2)
                (extendedTriangle_mem_outerDomain hc' hp.1)).comp (x := p.1) (by fun_prop)
        apply le_on_extended_outer_triangle hp.1 continuousAt_const hCont
        intro z hz
        have h := hBound (z, p.2) ⟨⟨hz.1, hz.2.1, hz.2.2.le⟩, hp.2⟩
        exact h
      change outerHessian γ c p = m at hpEq
      rw [hpEq] at hp'
      exact (le_div_iff₀ hPow).mpr (by simpa [mul_comm] using hp')
  rw [optimalPhysicalModulus, hMax.csSup_eq]
  exact hNorm

/-- The sharp small-cap curvature coefficient when only the outer weight is positive. -/
theorem pure_outer_curvature_limit :
    let readCost := fun input : ℝ × (ℝ × ℝ) => transformedCost 0 0 input.1 input.2
    ∀ {γ : ℝ}, 0 < γ →
    let L := γ * (7 - Real.sqrt 41)
    (Tendsto (fun c : ℝ => c ^ 5 * sSup {m | ConvexOn ℝ (depthTriangle c)
      (fun z => readCost (γ, z) - m / 2 * (z.1 ^ 2 + z.2 ^ 2))}) (𝓝[>] 0) (𝓝 L)) ∧
    (∃ d : ℝ × ℝ, d.1 ^ 2 + d.2 ^ 2 = 1 ∧ lineHessian (limitingCost 0 0 γ) (0, 1) d = L) ∧
    (∀ (z d : ℝ × ℝ), 0 ≤ z.1 → z.1 < z.2 → z.2 ≤ 1 → d.1 ^ 2 + d.2 ^ 2 = 1 →
      L ≤ lineHessian (limitingCost 0 0 γ) z d) ∧
    ∀ (z d : ℝ × ℝ), 0 ≤ z.1 → z.1 < z.2 → z.2 ≤ 1 → d.1 ^ 2 + d.2 ^ 2 = 1 →
      z ≠ (0, 1) → L < lineHessian (limitingCost 0 0 γ) z d := by
  intro readCost γ hγ L
  have hAtZero (z d : ℝ × ℝ) :
      lineHessian (limitingCost 0 0 γ) z d = γ * lineHessian (limitingCost 0 0 1) z d := by
    have hCost (y : ℝ × ℝ) : limitingCost 0 0 γ y = γ * limitingCost 0 0 1 y := by
      simp [limitingCost, div_eq_mul_inv]
    unfold lineHessian
    simp_rw [hCost]
    exact iteratedDeriv_const_mul_field γ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · change Tendsto (fun c => c ^ 5 * optimalPhysicalModulus γ c) (𝓝[>] 0)
      (𝓝 (γ * (7 - Real.sqrt 41)))
    rw [← optimalOuterHessian_zero hγ]
    refine (optimalOuterHessian_tendsto hγ).congr' ?_
    have hUpper : ∀ᶠ c : ℝ in 𝓝[>] 0, c ≤ 1 :=
      nhdsWithin_le_nhds (Iic_mem_nhds (show (0 : ℝ) < 1 by norm_num))
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)), hUpper] with c hc hc₁
    exact (optimalPhysicalModulus_mul_pureOuter hγ ⟨hc,hc₁⟩).symm
  · obtain ⟨d, hd, hEq⟩ := outerHessian_boundary_attained
    exact ⟨d, hd, by rw [hAtZero, hEq]⟩
  · rintro ⟨u, v⟩ d hu huv hv hd
    rw [hAtZero]
    exact mul_le_mul_of_nonneg_left (outerHessian_boundary_min hu huv hv d hd) hγ.le
  · rintro ⟨u, v⟩ d hu huv hv hd hz
    rw [hAtZero]
    exact mul_lt_mul_of_pos_left (strict_of_gap_or_depth hu huv hv hz d hd) hγ


end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureOuterCurvatureLimit
