/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleRadialComparison
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleRadialComparison
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Relative finite-scale comparison for the moving-cap radial term. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap

/-! The centered radial difference has one coefficient through the cap threshold. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleRadialComparison

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
open private diagonalCurvature_deriv from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
open private radialSlopeFactor from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SubcriticalJointWeakGap

private theorem derivative_factorization {rho c x : ℝ} (hc : 0 < c) (hx : 0 < x)
    (hcx : c*x < 1) (hroot : anchorRadialNumerator rho = 0) :
    HasDerivAt (diagonalCurvature c) (radialSlopeFactor rho c x * (x-rho/c)) x := by
  convert diagonalCurvature_deriv (c := c) hx hcx using 1
  unfold radialSlopeFactor anchorRadialNumerator at *
  field_simp [hc.ne', hx.ne', (sub_pos.mpr hcx).ne']
  linear_combination hroot

private theorem radial_pair {rho c a b : ℝ} (hc : c ∈ Ioo 0 1)
    (ha : 0 < a) (hab : a < b) (hb : b ≤ 1)
    (hroot : anchorRadialNumerator rho = 0) (hne : ∀ x ∈ Ioo a b, x ≠ rho/c) :
    ∃ x ∈ Ioo a b,
      diagonalCurvature c b - diagonalCurvature c a =
        radialSlopeFactor rho c x / 2 * ((b-rho/c)^2-(a-rho/c)^2) := by
  have hd {x} (hx : x ∈ Icc a b) :=
    derivative_factorization hc.1 (ha.trans_le hx.1)
      ((mul_le_of_le_one_right hc.1.le (hx.2.trans hb)).trans_lt hc.2) hroot
  have hg (x : ℝ) : HasDerivAt (fun z : ℝ => (z-rho/c)^2) (2*(x-rho/c)) x := by
    convert ((hasDerivAt_id x).sub_const (rho/c)).pow 2 using 1 <;> simp
    funext z
    rfl
  obtain ⟨x,hx,hEq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
    (diagonalCurvature c) (fun x => radialSlopeFactor rho c x * (x-rho/c)) hab
    (fun _ hs => (hd hs).continuousAt.continuousWithinAt)
    (fun _ hs => hd ⟨hs.1.le,hs.2.le⟩)
    (fun z : ℝ => (z-rho/c)^2) (fun x => 2*(x-rho/c))
    (fun x _ => (hg x).continuousAt.continuousWithinAt) (fun x _ => hg x)
  refine ⟨x,hx,?_⟩
  have he := mul_right_cancel₀ (sub_ne_zero.mpr (hne x hx))
    (show (((b-rho/c)^2-(a-rho/c)^2) * radialSlopeFactor rho c x) * (x-rho/c) =
      ((diagonalCurvature c b-diagonalCurvature c a) * 2) * (x-rho/c) by
      rw [mul_assoc,hEq,mul_assoc])
  linarith only [he, show radialSlopeFactor rho c x / 2 * ((b-rho/c)^2-(a-rho/c)^2)
      = (((b-rho/c)^2-(a-rho/c)^2)*radialSlopeFactor rho c x)/2 by ring]

private theorem radial_baseline_witness {rho c m : ℝ} (hrho : 0 < rho)
    (hc : c ∈ Ioo 0 1) (hm : m ∈ Ioc 0 1) (hroot : anchorRadialNumerator rho = 0) :
    let z := min 1 (rho/c)
    ∃ x ∈ uIcc m z,
      diagonalCurvature c m - diagonalCurvature c z =
        radialSlopeFactor rho c x / 2 * ((m-rho/c)^2-(z-rho/c)^2) := by
  intro z
  have hz : 0 < z := lt_min zero_lt_one (div_pos hrho hc.1)
  have hz1 : z ≤ 1 := min_le_left ..
  have hzf : z ≤ rho/c := min_le_right ..
  rcases lt_trichotomy m z with h | h | h
  · obtain ⟨x,hx,he⟩ := radial_pair hc hm.1 h hz1 hroot
      (fun _ hx => (hx.2.trans_le hzf).ne)
    refine ⟨x,?_,?_⟩
    · simpa only [uIcc_of_le h.le] using ⟨hx.1.le,hx.2.le⟩
    · linarith only [he, show radialSlopeFactor rho c x / 2 * ((m-rho/c)^2-(z-rho/c)^2)
        = -(radialSlopeFactor rho c x / 2 * ((z-rho/c)^2-(m-rho/c)^2)) by ring]
  · subst m
    exact ⟨z, left_mem_uIcc, by simp⟩
  · have hFree : z = rho/c := min_eq_right (by
      by_contra! hw
      have hz' : z = 1 := min_eq_left hw.le
      exact (h.trans_le hm.2).ne hz')
    obtain ⟨x,hx,he⟩ := radial_pair hc hz h hm.2 hroot
      (fun _ hx => (hFree ▸ hx.1).ne')
    exact ⟨x, by
      simpa only [uIcc_comm (a := m) (b := z), uIcc_of_le h.le] using
        (show x ∈ Icc z m from ⟨hx.1.le,hx.2.le⟩),he⟩

/-- The radial coefficient error is linear in the displacement from the moving-cap threshold. -/
theorem finite_scale_radial_comparison :
    let readCurvature := fun input : ℝ × ℝ => diagonalCurvature input.1 input.2
    ∀ {rho : ℝ}, rho ∈ Ioo 0 1 → anchorRadialNumerator rho = 0 →
    ∃ C ≥ 0, ∃ eta > 0, ∀ {c m : ℝ}, c ∈ Ioo 0 1 → m ∈ Ioc 0 1 →
      |c-rho|+1-m < eta →
      let z := min 1 (rho/c)
      let R := (m-rho/c)^2-(z-rho/c)^2
      let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
      0 ≤ R ∧ |readCurvature (c,m)-readCurvature (c,z)-D*R| ≤ C*(|c-rho|+1-m)*R := by
  intro readCurvature rho hRho hroot
  let K (p : ℝ × ℝ) := radialSlopeFactor rho p.1 p.2 / 2
  have hSmooth : ContDiffAt ℝ 1 K (rho,1) := by
    unfold K radialSlopeFactor
    fun_prop (disch := first | positivity | simp [(sub_pos.mpr hRho.2).ne'])
  obtain ⟨L,U,hU,hLip⟩ := hSmooth.exists_lipschitzOnWith
  obtain ⟨d,hd,hBall⟩ := Metric.mem_nhds_iff.mp hU
  let T := 1+2/rho
  have hTone : 1 ≤ T := le_add_of_nonneg_right (div_nonneg (by norm_num) hRho.1.le)
  have hT : 0 < T := zero_lt_one.trans_le hTone
  refine ⟨(L : ℝ)*T, mul_nonneg L.coe_nonneg hT.le, min (rho/2) (d/T),
    lt_min (half_pos hRho.1) (div_pos hd hT), ?_⟩
  intro c m hc hm hSmall z R D
  let E := |c-rho|+1-m
  have hE : 0 ≤ E := by dsimp [E]; linarith [abs_nonneg (c-rho),hm.2]
  have hEl : E < rho/2 := hSmall.trans_le (min_le_left _ _)
  have hEr : E < d/T := hSmall.trans_le (min_le_right _ _)
  have hHalf : rho/2 < c := by
    have ha := neg_abs_le (c-rho)
    dsimp [E] at hEl
    linarith [hm.2]
  have hZ : 1-z ≤ (2/rho)*|c-rho| := by
    by_cases h : rho/c ≤ 1
    · rw [show z = rho/c from min_eq_right h]
      have h0 := (div_le_one hc.1).mp h
      have hAbs : 0 ≤ c-rho := sub_nonneg.mpr h0
      rw [abs_of_nonneg hAbs]
      have hInv : 1/c ≤ 2/rho := by
        apply (div_le_div_iff₀ hc.1 hRho.1).2
        linarith
      calc
        1-rho/c = (1/c)*(c-rho) := by field_simp [hc.1.ne']
        _ ≤ 2/rho*(c-rho) := mul_le_mul_of_nonneg_right hInv hAbs
    · rw [show z = 1 from min_eq_left (le_of_lt (lt_of_not_ge h)),sub_self]
      exact mul_nonneg (div_nonneg (by norm_num) hRho.1.le) (abs_nonneg _)
  have hR : 0 ≤ R := by
    by_cases h : rho/c ≤ 1
    · dsimp [R]
      rw [show z = rho/c from min_eq_right h,sub_self,zero_pow (by decide : (2:ℕ) ≠ 0),sub_zero]
      exact sq_nonneg _
    · dsimp [R]
      rw [show z = 1 from min_eq_left (le_of_lt (lt_of_not_ge h))]
      have h0 : 0 ≤ rho/c-1 := sub_nonneg.mpr (lt_of_not_ge h).le
      nlinarith only [mul_nonneg (sub_nonneg.mpr hm.2) h0, sq_nonneg (1-m)]
  obtain ⟨x,hx,hExact⟩ := radial_baseline_witness hRho.1 hc hm hroot
  change x ∈ uIcc m z at hx
  change _ = K (c,x) * R at hExact
  have hTE : E ≤ T*E := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hTone hE
  have haE : |c-rho| ≤ E := by dsimp [E]; linarith [hm.2]
  have hmE : 1-m ≤ T*E := by dsimp [E] at hTE; linarith [abs_nonneg (c-rho)]
  have hzE : 1-z ≤ T*E := hZ.trans <|
    (mul_le_mul_of_nonneg_left haE (div_nonneg (by norm_num) hRho.1.le)).trans
      (mul_le_mul_of_nonneg_right (show 2/rho ≤ T by dsimp [T]; linarith) hE)
  have hxBox : x ∈ Icc (1-T*E) 1 := uIcc_subset_Icc
    ⟨by linarith,hm.2⟩ ⟨by linarith,min_le_left _ _⟩ hx
  have hDist : dist (c,x) (rho,1) ≤ T*E := by
    rw [Prod.dist_eq]
    refine max_le ((by simpa only [Real.dist_eq] using haE.trans hTE)) ?_
    rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr hxBox.2)]
    linarith [hxBox.1]
  have hX : (c,x) ∈ U := hBall <| Metric.mem_ball.mpr <| hDist.trans_lt <| by
    have h := (lt_div_iff₀ hT).mp hEr
    linarith
  have hBase : (rho,(1:ℝ)) ∈ U := mem_of_mem_nhds hU
  have hK : K (rho,1) = D := by
    dsimp [K,radialSlopeFactor,D]
    field_simp [(sub_pos.mpr hRho.2).ne']
    ring
  have hD := (hLip.dist_le_mul (c,x) hX (rho,1) hBase).trans (mul_le_mul_of_nonneg_left hDist L.coe_nonneg)
  rw [Real.dist_eq,hK] at hD
  refine ⟨hR,?_⟩
  change |diagonalCurvature c m-diagonalCurvature c z-D*R| ≤ _
  rw [hExact,← sub_mul,abs_mul,abs_of_nonneg hR]
  simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hD hR

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleRadialComparison
