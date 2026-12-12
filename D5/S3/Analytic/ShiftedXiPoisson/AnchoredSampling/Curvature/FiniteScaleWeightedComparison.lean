/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeightedComparison
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FiniteScaleWeightedComparison
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Finite-scale weighted Hessian bounds with mean-direction control and a recovery trial. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.ProfileHalfGap
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleRadialComparison
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleAnchorComparison
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleGapComparison

/-! Compare the centered weighted Hessian with the moving-cap profile. -/

set_option autoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeightedComparison

open Set
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FiniteScaleAnchorComparison FiniteScaleGapComparison FiniteScaleRadialComparison
open FixedCapAnchorRadial FixedCapWeakGap WeightedCappedLimit
open private anchor_radial_root anchorRadialNumerator_strictAnti from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial


private theorem absorb_direction_error {A P H G s kappa eta : ℝ}
    (hA : 0 ≤ A) (hP : 0 ≤ P) (hG : 0 ≤ G) (hs : 0 ≤ s)
    (hk : 0 < kappa) (heta : eta ≤ 1/4)
    (hAnchor : (1-eta)*A+kappa*s ≤ H-P)
    (hGap : (1-eta-s/2)*G ≤ P)
    (hLow : H ≤ kappa/4) :
    (1-eta)*(A+G)+(kappa/2)*s ≤ H := by
  have hA' := mul_nonneg (show 0 ≤ 1-eta by linarith) hA
  have hs' : s ≤ 1/4 := le_of_mul_le_mul_left (by linarith [hAnchor,hA',hP,hLow]) hk
  have hP' : G/2 ≤ P := by
    have hcoef : (1/2:ℝ) ≤ 1-eta-s/2 := by linarith
    nlinarith only [mul_le_mul_of_nonneg_right hcoef hG,hGap]
  have hAbsorb : G ≤ kappa := by
    linarith only [hP',hAnchor,hA',mul_nonneg hk.le hs,hLow,hk]
  have hDir := mul_le_mul_of_nonneg_right hAbsorb hs
  nlinarith only [hAnchor,hGap,hDir]

set_option maxHeartbeats 500000 in
-- The three estimates use different local distances and coefficient normalizations.
private theorem weighted_lower {rho : ℝ} (hrho : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0) :
    let A := (30*rho^2-33*rho+36)/(1-rho)
    let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
    let b := leadingGap rho 1
    ∃ C ≥ 0, ∃ k > 0, ∃ eta > 0,
      ∀ {c m g eps s : ℝ}, c ∈ Ioo 0 1 → 0 < g → g < m → m+g ≤ 1 →
        0 ≤ eps → s ∈ Icc 0 1 → |c-rho|+1-(m-g) < eta →
        ∀ {d : ℝ × ℝ}, euclideanSquare d = 1 →
        let E := |c-rho|+1-(m-g)
        let z := min 1 (rho/c)
        let R := (m-rho/c)^2-(z-rho/c)^2
        let H := lineHessian (normalizeCost 1 (eps*s) (eps*(1-s)) c) (m-g,m+g) d -
          diagonalCurvature c z
        H ≤ k/4 →
          (1-C*E)*(A*g^2+D*R+eps*b/g^3)+k/2*(d.1+d.2)^2 ≤ H := by
  intro A D b
  obtain ⟨Ca,hCa,k,hk,ea,hea,hAest⟩ := finite_scale_anchor_comparison hRoot
  obtain ⟨Cr,hCr,er,her,hRest⟩ := finite_scale_radial_comparison hrho hRoot
  obtain ⟨Cg,hCg,eg,heg,hGest⟩ := finite_scale_gap_comparison hrho
  have hA : 0 < A := by
    dsimp [A]
    apply div_pos _ (sub_pos.mpr hrho.2)
    nlinarith [sq_nonneg (rho-11/20)]
  have hD : 0 < D := by
    dsimp [D]
    have hDen : 0 < 1-rho := sub_pos.mpr hrho.2
    apply div_pos (mul_pos hrho.1 _) (by positivity)
    nlinarith [sq_nonneg (rho-53/72)]
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hrho.2)
  let C := max (Ca/A) (max (Cr/D) (Cg/b))
  have hC : 0 ≤ C := (div_nonneg hCa hA.le).trans (le_max_left _ _)
  have hCePos : 0 < 4*(C+1) := by positivity
  have hePos : 0 < 1/(4*(C+1)) := by positivity
  refine ⟨C,hC,k,hk,min ea (min er (min eg (1/(4*(C+1))))),
    lt_min hea (lt_min her (lt_min heg hePos)),?_⟩
  intro c m g eps s hc hg hgm hmG heps hs hnear d hd E z R H hLow
  have hE : 0 ≤ E := by dsimp [E]; linarith [abs_nonneg (c-rho)]
  have hDepth : |c-rho|+1-m ≤ E := by dsimp [E]; linarith
  have hDepth0 : 0 ≤ |c-rho|+1-m := by linarith [abs_nonneg (c-rho)]
  have hCa' : Ca ≤ C*A := (div_le_iff₀ hA).mp (le_max_left _ _)
  have hCr' : Cr ≤ C*D :=
    (div_le_iff₀ hD).mp ((le_max_left (Cr/D) (Cg/b)).trans (le_max_right _ _))
  have hCg' : Cg ≤ C*b :=
    (div_le_iff₀ hb).mp ((le_max_right (Cr/D) (Cg/b)).trans (le_max_right _ _))
  have hCE : C*E ≤ 1/4 := by
    have hBound := hnear.trans_le ((min_le_right ea _).trans
      ((min_le_right er _).trans (min_le_right eg _)))
    have hProd := (lt_div_iff₀ hCePos).mp hBound
    nlinarith only [hProd,hE]
  have hNearA := hDepth.trans_lt (hnear.trans_le (min_le_left ea _))
  have hNearR := hDepth.trans_lt (hnear.trans_le
    ((min_le_right ea _).trans (min_le_left er _)))
  have hNearG := hnear.trans_le ((min_le_right ea _).trans
    ((min_le_right er _).trans (min_le_left eg _)))
  have hm : m ∈ Ioc 0 1 := ⟨by linarith, by linarith⟩
  have hAlo := (hAest hc hg.le hgm hmG hNearA).1 d hd
  have ⟨hR,hRerr⟩ := hRest hc hm hNearR
  have hRlo : D*R-Cr*(|c-rho|+1-m)*R ≤ diagonalCurvature c m-diagonalCurvature c z := by
    let x := Cr*(|c-rho|+1-m)*R
    let y := D*R
    let a := diagonalCurvature c m-diagonalCurvature c z
    have hAbs : |a-y| ≤ x := hRerr
    have hLower : -x ≤ a-y := (abs_le.mp hAbs).1
    change y-x ≤ a
    linarith only [hLower]
  let J : ℝ := s * lineHessian (normalizeCost 0 1 0 c) (m-g,m+g) d +
    (1-s) * lineHessian (normalizeCost 0 0 1 c) (m-g,m+g) d
  let G : ℝ := eps*b/g^3
  let P : ℝ := eps*J
  let q : ℝ := (d.1+d.2)^2
  have hCap : c ∈ Ioc 0 1 := ⟨hc.1,hc.2.le⟩
  have hu : 0 < m-g := sub_pos.mpr hgm
  have huv : m-g < m+g := by linarith only [hg]
  have hp : ((m-g,m+g),d) ∈ cappedUnitDirections := by
    change (0 < m-g ∧ m-g < m+g ∧ m+g ≤ 1) ∧ euclideanSquare d = 1
    exact ⟨⟨hu,huv,hmG⟩,hd⟩
  have hI := fixedCap_inner_hessian_nonneg (β := 1) (by norm_num) hCap hp
  have hO := fixedCap_outer_hessian_nonneg (γ := 1) (by norm_num) hCap hp
  have hShare : 0 ≤ 1-s := sub_nonneg.mpr hs.2
  have hJ : 0 ≤ J := by
    change 0 ≤ s * lineHessian (normalizeCost 0 1 0 c) (m-g,m+g) d +
      (1-s) * lineHessian (normalizeCost 0 0 1 c) (m-g,m+g) d
    exact add_nonneg (mul_nonneg hs.1 hI) (mul_nonneg hShare hO)
  have hSplit : H = lineHessian (normalizeCost 1 0 0 c) (m-g,m+g) d -
      diagonalCurvature c z + P := by
    dsimp only [H,P,J]
    rw [hessian_add_weights (α := 1) (β := eps*s) (γ := eps*(1-s)) hCap hp]
    ring
  have hgEq : halfGap (m-g,m+g) = g := by unfold halfGap; dsimp; ring
  have hGap := hGest (u := m-g) (v := m+g) hc (sub_pos.mpr hgm)
    (by linarith) hmG hs hNearG d hd
  have hGap' : |g^3*J-b*(1-q/2)| ≤ Cg*E := by
    simpa only [hgEq] using hGap
  have hGapCorr : b*(1-C*E-q/2) ≤ g^3*J := by
    have hMul := mul_le_mul_of_nonneg_right hCg' hE
    nlinarith only [(abs_le.mp hGap').1,hMul]
  have hGlo : (1-C*E-q/2)*G ≤ P := by
    have hTimes := mul_le_mul_of_nonneg_left hGapCorr heps
    dsimp only [G,P]
    apply (le_of_mul_le_mul_right _ (pow_pos hg 3))
    calc
      (1-C*E-q/2)*(eps*b/g^3)*g^3 = eps*(b*(1-C*E-q/2)) := by
        field_simp [hg.ne']
      _ ≤ eps*(g^3*J) := hTimes
      _ = eps*J*g^3 := by ring
  have hAR : (1-C*E)*(A*g^2+D*R)+k*q ≤ H-P := by
    have h1 := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hDepth hCa).trans
        (mul_le_mul_of_nonneg_right hCa' hE)) (sq_nonneg g)
    have h2 := mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_left hDepth hCr).trans
        (mul_le_mul_of_nonneg_right hCr' hE)) hR
    change diagonalCurvature c m + (A-Ca*(|c-rho|+1-m))*g^2+k*q ≤ _ at hAlo
    rw [hSplit]
    nlinarith only [h1,h2,hAlo,hRlo]
  have hL : 0 ≤ A*g^2+D*R := add_nonneg (mul_nonneg hA.le (sq_nonneg g)) (mul_nonneg hD.le hR)
  have hG : 0 ≤ G := div_nonneg (mul_nonneg heps hb.le) (pow_nonneg hg.le 3)
  have h := absorb_direction_error hL (mul_nonneg heps hJ) hG (sq_nonneg (d.1+d.2))
    hk hCE hAR hGlo hLow
  exact h


set_option maxHeartbeats 500000 in
private theorem weighted_upper {rho : ℝ} (hrho : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0) :
    let A := (30*rho^2-33*rho+36)/(1-rho)
    let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
    let b := leadingGap rho 1
    let d := (Real.sqrt 2/2,-(Real.sqrt 2/2))
    ∃ C ≥ 0, ∃ eta > 0,
      ∀ {c m g eps s : ℝ}, c ∈ Ioo 0 1 → 0 < g → g < m → m+g ≤ 1 →
        0 ≤ eps → s ∈ Icc 0 1 → |c-rho|+1-(m-g) < eta →
        let E := |c-rho|+1-(m-g)
        let z := min 1 (rho/c)
        let R := (m-rho/c)^2-(z-rho/c)^2
        let H := lineHessian (normalizeCost 1 (eps*s) (eps*(1-s)) c) (m-g,m+g) d -
          diagonalCurvature c z
        H ≤ (1+C*E)*(A*g^2+D*R+eps*b/g^3) := by
  intro A D b d
  obtain ⟨Ca,hCa,k,hk,ea,hea,hAest⟩ := finite_scale_anchor_comparison hRoot
  obtain ⟨Cr,hCr,er,her,hRest⟩ := finite_scale_radial_comparison hrho hRoot
  obtain ⟨Cg,hCg,eg,heg,hGest⟩ := finite_scale_gap_comparison hrho
  have hA : 0 < A := by
    dsimp [A]
    apply div_pos _ (sub_pos.mpr hrho.2)
    nlinarith [sq_nonneg (rho-11/20)]
  have hD : 0 < D := by
    dsimp [D]
    have hDen : 0 < 1-rho := sub_pos.mpr hrho.2
    apply div_pos (mul_pos hrho.1 _) (by positivity)
    nlinarith [sq_nonneg (rho-53/72)]
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hrho.2)
  let C := max (Ca/A) (max (Cr/D) (Cg/b))
  have hC : 0 ≤ C := (div_nonneg hCa hA.le).trans (le_max_left _ _)
  have hCePos : 0 < 4*(C+1) := by positivity
  have hePos : 0 < 1/(4*(C+1)) := by positivity
  refine ⟨C,hC,min ea (min er (min eg (1/(4*(C+1))))),
    lt_min hea (lt_min her (lt_min heg hePos)),?_⟩
  intro c m g eps s hc hg hgm hmG heps hs hnear E z R H
  have hE : 0 ≤ E := by dsimp [E]; linarith [abs_nonneg (c-rho)]
  have hDepth : |c-rho|+1-m ≤ E := by dsimp [E]; linarith
  have hDepth0 : 0 ≤ |c-rho|+1-m := by linarith [abs_nonneg (c-rho)]
  have hCa' : Ca ≤ C*A := (div_le_iff₀ hA).mp (le_max_left _ _)
  have hCr' : Cr ≤ C*D :=
    (div_le_iff₀ hD).mp ((le_max_left (Cr/D) (Cg/b)).trans (le_max_right _ _))
  have hCg' : Cg ≤ C*b :=
    (div_le_iff₀ hb).mp ((le_max_right (Cr/D) (Cg/b)).trans (le_max_right _ _))
  have hCE : C*E ≤ 1/4 := by
    have hBound := hnear.trans_le ((min_le_right ea _).trans
      ((min_le_right er _).trans (min_le_right eg _)))
    have hProd := (lt_div_iff₀ hCePos).mp hBound
    nlinarith only [hProd,hE]
  have hNearA := hDepth.trans_lt (hnear.trans_le (min_le_left ea _))
  have hNearR := hDepth.trans_lt (hnear.trans_le
    ((min_le_right ea _).trans (min_le_left er _)))
  have hNearG := hnear.trans_le ((min_le_right ea _).trans
    ((min_le_right er _).trans (min_le_left eg _)))
  have hm : m ∈ Ioc 0 1 := ⟨by linarith, by linarith⟩
  have hAhi := (hAest hc hg.le hgm hmG hNearA).2
  have ⟨hR,hRerr⟩ := hRest hc hm hNearR
  have hRhi : diagonalCurvature c m-diagonalCurvature c z ≤ D*R+Cr*(|c-rho|+1-m)*R := by
    let x := Cr*(|c-rho|+1-m)*R
    let y := D*R
    let a := diagonalCurvature c m-diagonalCurvature c z
    have hAbs : |a-y| ≤ x := hRerr
    have hUpper : a-y ≤ x := (abs_le.mp hAbs).2
    change a ≤ y+x
    linarith only [hUpper]
  have hAnti : d.1+d.2 = 0 := by simp [d]
  have hUnit : euclideanSquare d = 1 := by
    unfold euclideanSquare
    dsimp [d]
    have hSq : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)
    nlinarith only [hSq]
  let J : ℝ := s * lineHessian (normalizeCost 0 1 0 c) (m-g,m+g) d +
    (1-s) * lineHessian (normalizeCost 0 0 1 c) (m-g,m+g) d
  let G : ℝ := eps*b/g^3
  let P : ℝ := eps*J
  have hCap : c ∈ Ioc 0 1 := ⟨hc.1,hc.2.le⟩
  have hu : 0 < m-g := sub_pos.mpr hgm
  have huv : m-g < m+g := by linarith only [hg]
  have hp : ((m-g,m+g),d) ∈ cappedUnitDirections := by
    change (0 < m-g ∧ m-g < m+g ∧ m+g ≤ 1) ∧ euclideanSquare d = 1
    exact ⟨⟨hu,huv,hmG⟩,hUnit⟩
  have hSplit : H = lineHessian (normalizeCost 1 0 0 c) (m-g,m+g) d -
      diagonalCurvature c z + P := by
    dsimp only [H,P,J]
    rw [hessian_add_weights (α := 1) (β := eps*s) (γ := eps*(1-s)) hCap hp]
    ring
  have hgEq : halfGap (m-g,m+g) = g := by unfold halfGap; dsimp; ring
  have hGap := hGest (u := m-g) (v := m+g) hc hu huv hmG hs hNearG d hUnit
  have hGap' : |g^3*J-b| ≤ Cg*E := by
    simpa only [hgEq,hAnti,zero_pow (by decide : (2:ℕ) ≠ 0),zero_div,sub_zero,mul_one] using hGap
  have hGapCorr : g^3*J ≤ b*(1+C*E) := by
    have hMul := mul_le_mul_of_nonneg_right hCg' hE
    nlinarith only [(abs_le.mp hGap').2,hMul]
  have hGhi : P ≤ (1+C*E)*G := by
    have hTimes := mul_le_mul_of_nonneg_left hGapCorr heps
    dsimp only [G,P]
    apply (le_of_mul_le_mul_right _ (pow_pos hg 3))
    calc
      eps*J*g^3 = eps*(g^3*J) := by ring
      _ ≤ eps*(b*(1+C*E)) := hTimes
      _ = (1+C*E)*(eps*b/g^3)*g^3 := by
        field_simp [hg.ne']
  have h1 := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hDepth hCa).trans
      (mul_le_mul_of_nonneg_right hCa' hE)) (sq_nonneg g)
  have h2 := mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left hDepth hCr).trans
      (mul_le_mul_of_nonneg_right hCr' hE)) hR
  change lineHessian (normalizeCost 1 0 0 c) (m-g,m+g) d ≤
    diagonalCurvature c m+(A+Ca*(|c-rho|+1-m))*g^2 at hAhi
  have hUpper : H ≤ (1+C*E)*(A*g^2+D*R+G) := by
    rw [hSplit]
    nlinarith only [h1,h2,hAhi,hRhi,hGhi]
  exact hUpper

set_option maxHeartbeats 300000 in
private theorem recovery_geometry {rho c t y k : ℝ} (hRho : 0 < rho) (hCap : rho/2 ≤ c)
    (hTime : 0 < t) (hy : 0 < y) (hyK : y ≤ k) :
    let W := (1-rho/c)/t
    let g := t*y
    let m := 1-t*max W y
    let z := min 1 (rho/c)
    let L := 1+2/rho+2*k
    0 < g ∧ m+g ≤ 1 ∧
      |c-rho|+1-(m-g) ≤ L*(|c-rho|+t) ∧
      (m-rho/c)^2-(z-rho/c)^2 =
        t^2*((max 0 (y-W))^2-(max 0 (-W))^2) := by
  intro W g m z L
  have hC : 0 < c := by linarith only [hCap,hRho]
  have hk : 0 < k := hy.trans_le hyK
  have hW : t*W = 1-rho/c := by
    dsimp [W]
    field_simp [hTime.ne']
  have hG : 0 < g := mul_pos hTime hy
  have hL : m+g ≤ 1 := by
    have h := mul_le_mul_of_nonneg_left (le_max_right W y) hTime.le
    dsimp [m,g]
    linarith only [h]
  have hCapTerm : 1-rho/c ≤ (2/rho)*|c-rho| := by
    have hBase : 1-rho/c ≤ |c-rho|/c := by
      rw [show 1-rho/c = (c-rho)/c by field_simp [hC.ne']]
      exact div_le_div_of_nonneg_right (le_abs_self _) hC.le
    have hBound : 1/c ≤ 2/rho := by
      apply (div_le_iff₀ hC).2
      rw [show 2/rho*c = (2*c)/rho by ring]
      apply (le_div_iff₀ hRho).2
      linarith only [hCap]
    exact hBase.trans (by
      rw [div_eq_mul_inv, mul_comm (|c-rho|)]
      simpa only [one_div] using mul_le_mul_of_nonneg_right hBound (abs_nonneg _))
  have hMax : t*max W y ≤ (2/rho)*|c-rho|+t*k := by
    rw [mul_max_of_nonneg _ _ hTime.le]
    have hCap' : t*W ≤ (2/rho)*|c-rho| := by simpa only [hW] using hCapTerm
    have hK' : t*y ≤ t*k := mul_le_mul_of_nonneg_left hyK hTime.le
    have hA : 0 ≤ (2/rho)*|c-rho| := by positivity
    have hB : 0 ≤ t*k := by positivity
    exact max_le (hCap'.trans (le_add_of_nonneg_right hB))
      (hK'.trans (le_add_of_nonneg_left hA))
  have hE : |c-rho|+1-(m-g) ≤ L*(|c-rho|+t) := by
    dsimp [L,m,g]
    nlinarith only [hMax, mul_le_mul_of_nonneg_left hyK hTime.le,
      mul_nonneg hk.le (abs_nonneg (c-rho)),
      mul_nonneg (div_nonneg (by norm_num : (0:ℝ) ≤ 2) hRho.le) hTime.le, hTime]
  refine ⟨hG,hL,hE,?_⟩
  have hM : m-rho/c = -(t*max 0 (y-W)) := by
    dsimp only [m]
    rcases le_total y W with h | h
    · rw [max_eq_left h, max_eq_left (sub_nonpos.mpr h)]
      linarith only [hW]
    · rw [max_eq_right h, max_eq_right (sub_nonneg.mpr h)]
      nlinarith only [hW]
  have hZ : z-rho/c = -(t*max 0 (-W)) := by
    rcases le_total 1 (rho/c) with h | h
    · have hNW : 0 ≤ -W := by
        exact neg_nonneg.mpr ((div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr h) hTime.le))
      rw [max_eq_right hNW]
      dsimp only [z]
      rw [min_eq_left h]
      nlinarith only [hW]
    · have hNW : -W ≤ 0 := neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr h) hTime.le)
      rw [max_eq_left hNW]
      dsimp only [z]
      rw [min_eq_right h]
      ring
  rw [hM,hZ]
  ring


open ProfileHalfGap AllPathWeakGap

set_option maxHeartbeats 500000 in
private theorem weighted_recovery {rho : ℝ} (hrho : rho ∈ Ioo 0 1) (hRoot : anchorRadialNumerator rho = 0) :
    let A := (30*rho^2-33*rho+36)/(1-rho)
    let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
    let b := leadingGap rho 1
    let F := centeredProfile A b D
    let P := fun w => sInf (F w '' Ioi 0)
    let d := (Real.sqrt 2/2,-(Real.sqrt 2/2))
    ∃ y : ℝ → ℝ, (∀ w, 0 < y w ∧ F w (y w) = P w) ∧
      ∃ C ≥ 0, ∃ eta > 0, ∀ {c t s : ℝ}, c ∈ Ioo 0 1 → 0 < t →
        s ∈ Icc 0 1 → |c-rho|+t < eta →
        let W := (1-rho/c)/t
        let g := t*y W
        let m := 1-t*max W (y W)
        let z := min 1 (rho/c)
        0 < g ∧ g < m ∧ m+g ≤ 1 ∧
          lineHessian (normalizeCost 1 (t^5*s) (t^5*(1-s)) c) (m-g,m+g) d -
            diagonalCurvature c z ≤ (1+C*(|c-rho|+t))*t^2*P W := by
  intro A D b F P d
  have hA : 0 < A := by
    dsimp [A]
    apply div_pos _ (sub_pos.mpr hrho.2)
    nlinarith [sq_nonneg (rho-11/20)]
  have hD : 0 < D := by
    dsimp [D]
    have hDen : 0 < 1-rho := sub_pos.mpr hrho.2
    apply div_pos (mul_pos hrho.1 _) (by positivity)
    nlinarith [sq_nonneg (rho-53/72)]
  have hb : 0 < b := leadingGap_pos zero_lt_one (by simpa using hrho.2)
  obtain ⟨y,hy,_,_⟩ := centered_profile_optimizer hA hb hD
  obtain ⟨C,hC,eta,hEta,hUpper⟩ := weighted_upper hrho hRoot
  let k := (3*b/(2*A))^((5:ℝ)⁻¹)
  have hk : 0 < k := (hy 0).1.1.trans_le (hy 0).1.2
  let L := 1+2/rho+2*k
  have hR0 : 0 < rho := hrho.1
  have hL : 0 < L := by dsimp [L]; positivity
  refine ⟨y,fun w => ⟨(hy w).1.1,(hy w).2.2.1⟩,C*L,mul_nonneg hC hL.le,
    min (rho/2) (min 1 eta/L),lt_min (by positivity) (div_pos (lt_min zero_lt_one hEta) hL),?_⟩
  intro c t s hc ht hs hnear W g m z
  have hCap' : rho/2 ≤ c := by
    have hf := hnear.trans_le (min_le_left _ _)
    linarith only [hf,neg_abs_le (c-rho),ht]
  have hyW : 0 < y W := (hy W).1.1
  have hyK : y W ≤ k := (hy W).1.2
  obtain ⟨hg,hmG,hE,hR⟩ := recovery_geometry hrho.1 hCap' ht hyW hyK
  let E := |c-rho|+1-(m-g)
  have hEB : E ≤ L*(|c-rho|+t) := hE
  have hLocal : E < min 1 eta := hEB.trans_lt (by
    have hu := (lt_div_iff₀ hL).mp (hnear.trans_le (min_le_right _ _))
    simpa only [mul_comm] using hu)
  have hgm : g < m := by
    have hl : E < 1 := hLocal.trans_le (min_le_left _ _)
    change |c-rho|+1-(m-g) < 1 at hl
    linarith only [hl,abs_nonneg (c-rho)]
  refine ⟨hg,hgm,hmG,?_⟩
  have hNearEta : E < eta := hLocal.trans_le (min_le_right _ _)
  have h := hUpper hc hg hgm hmG (pow_nonneg ht.le 5) hs hNearEta
  let R := (m-rho/c)^2-(z-rho/c)^2
  let H : ℝ := lineHessian (normalizeCost 1 (t^5*s) (t^5*(1-s)) c) (m-g,m+g) d -
    diagonalCurvature c z
  change H ≤ (1+C*E)*(A*g^2+D*R+t^5*b/g^3) at h
  have hR' : R = t^2*((max 0 (y W-W))^2-(max 0 (-W))^2) := hR
  have hInv : t^5*b/g^3 = t^2*(b/(y W)^3) := by
    change t^5*b/(t*y W)^3 = t^2*(b/(y W)^3)
    field_simp [ht.ne',hyW.ne']
  have hValue : F W (y W) = P W := (hy W).2.2.1
  have hProfile : A*g^2+D*R+t^5*b/g^3 = t^2*P W := by
    rw [← hValue,hR',hInv]
    dsimp [g,F,centeredProfile]
    ring
  have hFpos : 0 ≤ P W := by
    rw [← hValue]
    have hRad : 0 ≤ (max 0 (y W-W))^2-(max 0 (-W))^2 := by
      apply sub_nonneg.mpr
      apply pow_le_pow_left₀ (le_max_left _ _)
      apply max_le_max le_rfl
      linarith only [hyW]
    change 0 ≤ A*(y W)^2 + b/(y W)^3 +
      D*((max 0 (y W-W))^2-(max 0 (-W))^2)
    exact add_nonneg (by positivity) (mul_nonneg hD.le hRad)
  rw [hProfile] at h
  apply h.trans
  have hCoef : 1+C*E ≤ 1+(C*L)*(|c-rho|+t) := by
    have hMul := mul_le_mul_of_nonneg_left hEB hC
    nlinarith only [hMul]
  have := mul_le_mul_of_nonneg_right hCoef (mul_nonneg (sq_nonneg t) hFpos)
  simpa only [mul_assoc] using this


/-- The local weighted lower bound and the feasible optimal-profile trial. -/
theorem finite_scale_weighted_comparison :
    let readH (p : ℝ × ℝ × ℝ × ℝ × ℝ × (ℝ × ℝ)) :=
      let (c,m,g,eps,s,d) := p
      lineHessian (normalizeCost 1 (eps*s) (eps*(1-s)) c) (m-g,m+g) d
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let A := (30*rho^2-33*rho+36)/(1-rho)
    let D := rho*(76-106*rho+72*rho^2)/(4*(1-rho)^2)
    let b := leadingGap rho 1
    let F := centeredProfile A b D
    let P := fun w => sInf (F w '' Ioi 0)
    let dMinus := (Real.sqrt 2/2,-(Real.sqrt 2/2))
    (∃ C ≥ 0, ∃ k > 0, ∃ eta > 0,
      ∀ {c m g eps s : ℝ}, c ∈ Ioo 0 1 → 0 < g → g < m → m+g ≤ 1 →
        0 ≤ eps → s ∈ Icc 0 1 → |c-rho|+1-(m-g) < eta →
        ∀ {d : ℝ × ℝ}, euclideanSquare d = 1 →
        let E := |c-rho|+1-(m-g)
        let z := min 1 (rho/c)
        let R := (m-rho/c)^2-(z-rho/c)^2
        let H := readH (c,m,g,eps,s,d)-diagonalCurvature c z
        H ≤ k/4 →
          (1-C*E)*(A*g^2+D*R+eps*b/g^3)+k/2*(d.1+d.2)^2 ≤ H) ∧
    ∃ y : ℝ → ℝ, (∀ w, 0 < y w ∧ F w (y w) = P w) ∧
      ∃ C ≥ 0, ∃ eta > 0, ∀ {c t s : ℝ}, c ∈ Ioo 0 1 → 0 < t →
        s ∈ Icc 0 1 → |c-rho|+t < eta →
        let W := (1-rho/c)/t
        let g := t*y W
        let m := 1-t*max W (y W)
        let z := min 1 (rho/c)
        0 < g ∧ g < m ∧ m+g ≤ 1 ∧
          readH (c,m,g,t^5,s,dMinus)-diagonalCurvature c z ≤
            (1+C*(|c-rho|+t))*t^2*P W := by
  intro readH rho hRoot
  obtain ⟨reference,⟨hInterval,hReference⟩,_⟩ := anchor_radial_root
  have hEq : rho = reference :=
    anchorRadialNumerator_strictAnti.injective (hRoot.trans hReference.symm)
  have hr : rho ∈ Ioo 0 1 := hEq ▸
    ⟨(by norm_num : 0 < (82224/100000 : ℝ)).trans hInterval.1,
      hInterval.2.trans (by norm_num)⟩
  exact ⟨weighted_lower hr hRoot, weighted_recovery hr hRoot⟩

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FiniteScaleWeightedComparison
