/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/ProfileHalfGap
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/ProfileHalfGap
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The centered weak-gap profile has a unique minimizer with a sharp offset modulus. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathWeakGap
import Mathlib.Topology.Order.IntermediateValue

/-! Optimal scalar half-gap and its stability in the moving-cap profile. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.ProfileHalfGap
open Set Filter Topology
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SaturatedMovingCapWeakGap
  (fifth_root_balance)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.AllPathWeakGap
  (centeredProfile)

private noncomputable def stationarity (A D w y : ℝ) :=
  2*y^4*(A*y+D*max 0 (y-w))

private theorem stationarity_strictMono {A D w : ℝ} (hA : 0 < A) (hD : 0 ≤ D) :
    StrictMonoOn (stationarity A D w) (Ici 0) := by
  intro x hx y hy hxy
  have hx0 : 0 ≤ x := hx
  have hy0 : 0 ≤ y := hy
  have hp5 : x^5 < y^5 := pow_lt_pow_left₀ hxy hx0 (by decide)
  have hp4 : x^4 ≤ y^4 := pow_le_pow_left₀ hx0 hxy.le _
  have hm : max 0 (x-w) ≤ max 0 (y-w) := max_le_max (le_refl _) (sub_le_sub_right hxy.le _)
  have hProd := mul_le_mul hp4 hm (le_max_left _ _) (pow_nonneg hy0 _)
  have hLinear := mul_lt_mul_of_pos_left hp5 (show 0 < 2*A by positivity)
  have hRadial := mul_le_mul_of_nonneg_left hProd (show 0 ≤ 2*D by positivity)
  unfold stationarity
  linarith only [hLinear,hRadial]

private theorem stationarity_exists {A b D w k : ℝ} (hb : 0 < b) (hD : 0 ≤ D)
    (hk : 0 < k) (hBal : 3*b=2*A*k^5) :
    ∃ z ∈ Ioc 0 k, stationarity A D w z = 3*b := by
  have hC : Continuous (stationarity A D w) := by
    unfold stationarity
    fun_prop
  have hAt : 3*b ∈ Icc (stationarity A D w 0) (stationarity A D w k) := by
    constructor
    · simp only [stationarity,zero_pow (by decide : (4 : ℕ) ≠ 0),mul_zero,zero_mul]
      positivity
    · rw [hBal]
      have hNonneg : 0 ≤ 2*k^4*D*max 0 (k-w) := by positivity
      unfold stationarity
      linarith only [hNonneg]
  obtain ⟨z,hZ,hEq⟩ := intermediate_value_Icc hk.le hC.continuousOn hAt
  have hz0 : z ≠ 0 := by
    intro hz
    subst z
    simp only [stationarity,zero_pow (by decide : (4 : ℕ) ≠ 0),mul_zero,zero_mul] at hEq
    linarith only [hb,hEq]
  exact ⟨z,⟨lt_of_le_of_ne hZ.1 hz0.symm,hZ.2⟩,hEq⟩

private theorem inv_cube_remainder {b y z : ℝ} (hy : 0 < y) (hz : 0 < z) :
    (b/y^3-b/z^3+(3*b/z^4)*(y-z)) * (y^3*z^4) =
      b*(y-z)^2*(3*y^2+2*y*z+z^2) := by
  field_simp [hy.ne',hz.ne']
  ring

private theorem inv_cube_tangent {b y z : ℝ} (hb : 0 ≤ b) (hy : 0 < y) (hz : 0 < z) :
    0 ≤ b/y^3-b/z^3+(3*b/z^4)*(y-z) := by
  apply nonneg_of_mul_nonneg_left _ (show 0 < y^3*z^4 by positivity)
  rw [inv_cube_remainder hy hz]
  positivity

private theorem inv_cube_tangent_on_scale {A b k y z : ℝ} (hb : 0 < b)
    (hy : 0 < y) (hz : 0 < z) (hyk : y ≤ k) (hzk : z ≤ k)
    (hBal : 3*b = 2*A*k^5) :
    4*A*(y-z)^2 ≤ b/y^3-b/z^3+(3*b/z^4)*(y-z) := by
  have hk := hy.trans_le hyk
  have hPow (i : ℕ) (hi : i ≤ 5) : y^i*z^(5-i) ≤ k^5 := by
    calc
      y^i*z^(5-i) ≤ k^i*k^(5-i) := mul_le_mul
        (pow_le_pow_left₀ hy.le hyk _) (pow_le_pow_left₀ hz.le hzk _)
        (pow_nonneg hz.le _) (pow_nonneg hk.le _)
      _ = k^5 := by rw [← pow_add, Nat.add_sub_cancel' hi]
  have h₁ := mul_le_mul_of_nonneg_right (hPow 1 (by decide)) (sq_nonneg y)
  have h₂ := mul_le_mul_of_nonneg_right (hPow 2 (by decide)) (mul_nonneg hy.le hz.le)
  have h₃ := mul_le_mul_of_nonneg_right (hPow 3 (by decide)) (sq_nonneg z)
  norm_num at h₁ h₂ h₃
  have hSum : 6*(y^3*z^4) ≤ k^5*(3*y^2+2*y*z+z^2) := by
    linarith only [h₁,h₂,h₃]
  have hMul := mul_le_mul_of_nonneg_right hSum (show 0 ≤ b*(y-z)^2 by positivity)
  apply le_of_mul_le_mul_right _ (show 0 < k^5*(y^3*z^4) by positivity)
  rw [mul_left_comm (b/y^3-b/z^3+(3*b/z^4)*(y-z)) (k^5),
    inv_cube_remainder hy hz]
  have hBalMul := congrArg (fun x : ℝ => x * (y-z)^2 * (y^3*z^4)) hBal
  linarith only [hMul,hBalMul]

private theorem pos_part_sq_tangent (w y z : ℝ) :
    0 ≤ (max 0 (y-w))^2-(max 0 (z-w))^2-2*(max 0 (z-w))*(y-z) := by
  rcases le_total z w with hz | hz
  · simp [max_eq_left (sub_nonpos.mpr hz)]
  · rw [max_eq_right (sub_nonneg.mpr hz)]
    rcases le_total y w with hy | hy
    · rw [max_eq_left (sub_nonpos.mpr hy)]
      nlinarith only [sq_nonneg (z-w),mul_nonneg (sub_nonneg.mpr hz) (sub_nonneg.mpr hy)]
    · rw [max_eq_right (sub_nonneg.mpr hy)]
      nlinarith only [sq_nonneg (y-z)]

private theorem centered_profile_strong_gap {A b D w y z : ℝ} (hb : 0 ≤ b) (hD : 0 ≤ D)
    (hy : 0 < y) (hz : 0 < z) (hs : stationarity A D w z = 3*b) :
    A*(y-z)^2 ≤ centeredProfile A b D w y-centeredProfile A b D w z := by
  have hStationary : 2*A*z+2*D*max 0 (z-w) = 3*b/z^4 := by
    apply (eq_div_iff (pow_ne_zero 4 hz.ne')).2
    unfold stationarity at hs
    linear_combination hs
  have hPole := inv_cube_tangent hb hy hz
  have hRadial := mul_nonneg hD (pos_part_sq_tangent w y z)
  rw [← hStationary] at hPole
  unfold centeredProfile
  linarith only [hPole,hRadial]

private theorem plateau_and_active {A b D k w z : ℝ} (hA : 0 < A) (hD : 0 < D)
    (hk : 0 < k) (hBal : 3*b=2*A*k^5) (hz : z ∈ Ioc 0 k)
    (hs : stationarity A D w z=3*b) :
    (k ≤ w → z=k) ∧ (w < k → max 0 w < z ∧ z<k) := by
  have hm := stationarity_strictMono (w := w) hA hD.le
  constructor
  · intro hw
    have hkEq : stationarity A D w k = 3*b := by
      rw [hBal]
      unfold stationarity
      rw [max_eq_left (sub_nonpos.mpr hw)]
      ring
    exact hm.injOn hz.1.le hk.le (hs.trans hkEq.symm)
  · intro hw
    have hKlt : z < k := by
      refine lt_of_le_of_ne hz.2 fun h => ?_
      rw [h,hBal] at hs
      have hExtra : 0 < 2*k^4*D*(k-w) := by positivity
      unfold stationarity at hs
      rw [max_eq_right (sub_nonneg.mpr hw.le)] at hs
      linarith only [hExtra,hs]
    refine ⟨max_lt hz.1 ?_,hKlt⟩
    by_contra! hzw
    have hEq : stationarity A D w z = 2*A*z^5 := by
      unfold stationarity
      rw [max_eq_left (sub_nonpos.mpr hzw)]
      ring
    have hP := mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ hKlt hz.1.le (by decide : (5 : ℕ) ≠ 0)) (show 0 < 2*A by positivity)
    linarith only [hP,hEq,hs,hBal]

private theorem stationarity_offset_antitone (A D y : ℝ) (hD : 0 ≤ D) :
    Antitone (fun w => stationarity A D w y) := by
  intro w₁ w₂ h
  dsimp only [stationarity]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add_right
  exact mul_le_mul_of_nonneg_left
    (max_le_max (le_refl _) (sub_le_sub_left h _)) hD

private theorem pole_drop {A b k x y : ℝ} (hA : 0 < A)
    (hBal : 3*b = 2*A*k^5) (hx : 0 < x) (hxy : x ≤ y) (hyk : y ≤ k) :
    8*A*(y-x) ≤ 3*b/x^4 - 3*b/y^4 := by
  have hy := hx.trans_le hxy
  have hk := hy.trans_le hyk
  have hpoly : 4*x^3 ≤ y^3 + y^2*x + y*x^2 + x^3 := by
    have h₁ : x^3 ≤ y^3 := pow_le_pow_left₀ hx.le hxy _
    have h₂ : x^2 * x ≤ y^2 * x :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hx.le hxy _) hx.le
    have h₃ : x * x^2 ≤ y * x^2 := mul_le_mul_of_nonneg_right hxy (sq_nonneg x)
    linarith only [h₁,h₂,h₃]
  have hden : x * y^4 ≤ k^5 := by
    calc
      x * y^4 ≤ k * k^4 := mul_le_mul (hxy.trans hyk)
        (pow_le_pow_left₀ hy.le hyk _) (pow_nonneg hy.le _) hk.le
      _ = k^5 := by ring
  have hPolyMul := mul_le_mul_of_nonneg_left hpoly
    (show 0 ≤ 2*k^5*(y-x) by positivity)
  have hDenMul := mul_le_mul_of_nonneg_left hden
    (show 0 ≤ 8*(y-x)*x^3 from
      mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hxy)) (by positivity))
  have hClear : 8*A*(y-x)*(x^4*y^4) ≤
      (3*b/x^4 - 3*b/y^4)*(x^4*y^4) := by
    rw [hBal]
    field_simp [hx.ne',hy.ne']
    nlinarith only [hPolyMul,hDenMul]
  exact le_of_mul_le_mul_right hClear (by positivity)

private theorem stationary_monotone_lipschitz {A b D k w₁ w₂ z₁ z₂ : ℝ}
    (hA : 0 < A) (hD : 0 < D) (hk : 0 < k) (hBal : 3*b=2*A*k^5)
    (hw : w₁ ≤ w₂) (h₁ : z₁ ∈ Ioc 0 k) (h₂ : z₂ ∈ Ioc 0 k)
    (hs₁ : stationarity A D w₁ z₁=3*b) (hs₂ : stationarity A D w₂ z₂=3*b) :
    0 ≤ z₂-z₁ ∧ z₂-z₁ ≤ D*(w₂-w₁)/(5*A+D) := by
  have hm := stationarity_strictMono (w := w₂) hA hD.le
  have hAnt := stationarity_offset_antitone A D z₁ hD.le hw
  have hz : z₁ ≤ z₂ := by
    by_contra! h
    have hlt := hm h₂.1.le h₁.1.le h
    linarith only [hlt,hAnt,hs₁,hs₂]
  constructor
  · exact sub_nonneg.mpr hz
  by_cases hkw : k ≤ w₁
  · have he₁ := (plateau_and_active hA hD hk hBal h₁ hs₁).1 hkw
    have he₂ := (plateau_and_active hA hD hk hBal h₂ hs₂).1 (hkw.trans hw)
    rw [he₁,he₂,sub_self]
    exact div_nonneg (mul_nonneg hD.le (sub_nonneg.mpr hw)) (by positivity)
  · have hW1 := ((plateau_and_active hA hD hk hBal h₁ hs₁).2 (lt_of_not_ge hkw)).1
    have hActive : w₁ ≤ z₁ := (le_max_right 0 w₁).trans hW1.le
    have hRad : z₂-z₁-(w₂-w₁) ≤ max 0 (z₂-w₂)-max 0 (z₁-w₁) := by
      rw [max_eq_right (sub_nonneg.mpr hActive)]
      linarith only [le_max_right 0 (z₂-w₂)]
    have hPole := pole_drop hA hBal h₁.1 hz h₂.2
    have hReduced (z w : ℝ) (hz : 0 < z) (h : stationarity A D w z = 3*b) :
        2*A*z+2*D*max 0 (z-w) = 3*b/z^4 := by
      apply (eq_div_iff (pow_ne_zero 4 hz.ne')).2
      unfold stationarity at h
      linear_combination h
    have hLower := mul_le_mul_of_nonneg_left hRad (show 0 ≤ 2*D by positivity)
    apply (le_div_iff₀ (show 0 < 5*A+D by positivity)).2
    linarith only [hPole,hLower,hReduced z₁ w₁ h₁.1 hs₁,hReduced z₂ w₂ h₂.1 hs₂]


private theorem lipschitz_sharp {A b D k : ℝ} (hA : 0 < A) (hD : 0 < D)
    (hk : 0 < k) (hBal : 3*b = 2*A*k^5) {z : ℝ → ℝ}
    (hz : ∀ w, z w ∈ Ioc 0 k ∧ stationarity A D w (z w) = 3*b)
    {L : ℝ} (hL : ∀ w₁ w₂, w₁ ≤ w₂ → z w₂-z w₁ ≤ L*(w₂-w₁)) :
    D/(5*A+D) ≤ L := by
  let slope (x : ℝ) := (A+D)/D + A*k*(k^3+k^2*x+k*x^2+x^3)/(D*x^4)
  have hzK := (plateau_and_active hA hD hk hBal (hz k).1 (hz k).2).1 le_rfl
  have hLeft (x : ℝ) (hx : 0 < x) (hxk : x < k) : 1 ≤ L*slope x := by
    let w := x+(A*x-3*b/(2*x^4))/D
    have hAx : A*x < 3*b/(2*x^4) := by
      apply (lt_div_iff₀ (by positivity)).2
      rw [hBal]
      have hp := mul_lt_mul_of_pos_left
        (pow_lt_pow_left₀ hxk hx.le (by decide : (5 : ℕ) ≠ 0))
        (show 0 < 2*A by positivity)
      linarith only [hp]
    have hwx : w < x := by
      unfold w
      linarith only [div_neg_of_neg_of_pos (sub_neg.mpr hAx) hD]
    have heq : stationarity A D w x = 3*b := by
      unfold stationarity
      rw [max_eq_right (sub_nonneg.mpr hwx.le)]
      unfold w
      field_simp [hx.ne',hD.ne']
      ring
    have hzEq := (stationarity_strictMono (w := w) hA hD.le).injOn
      (hz w).1.1.le hx.le ((hz w).2.trans heq.symm)
    have hGap : k-w = (k-x)*slope x := by
      unfold w slope
      rw [hBal]
      field_simp [hx.ne',hD.ne']
      ring
    have hbnd := hL w k (hwx.trans hxk).le
    rw [hzK,hzEq,hGap] at hbnd
    apply le_of_mul_le_mul_left _ (sub_pos.mpr hxk)
    linarith only [hbnd]
  have hC : ContinuousAt (fun x => L*slope x) k := by
    dsimp only [slope]
    fun_prop (disch := positivity)
  have hEv : ∀ᶠ x in 𝓝[<] k, 1 ≤ L*slope x := by
    have hNear : ∀ᶠ x in 𝓝[<] k, 0 < x :=
      mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds hk)
    filter_upwards [hNear,self_mem_nhdsWithin (s := Iio k)] with x hx hxk
    exact hLeft x hx hxk
  have hOne : 1 ≤ L*slope k := ge_of_tendsto hC.continuousWithinAt hEv
  have hSlope : slope k = (5*A+D)/D := by
    unfold slope
    field_simp [hk.ne',hD.ne']
    ring
  rw [hSlope] at hOne
  have hPos : 0 < 5*A+D := by positivity
  apply (div_le_iff₀ hPos).2
  have h := mul_le_mul_of_nonneg_right hOne hD.le
  rw [one_mul, mul_assoc, div_mul_cancel₀ _ hD.ne'] at h
  exact h


/-- The centered scalar profile has a unique optimizer with sharp offset modulus. -/
theorem centered_profile_optimizer :
    let readProfile := fun p : ℝ × ℝ × ℝ × ℝ × ℝ =>
      let (A,b,D,w,y) := p
      centeredProfile A b D w y
    ∀ {A b D : ℝ}, 0 < A → 0 < b → 0 < D →
    let k := (3*b/(2*A))^((5 : ℝ)⁻¹)
    let F (w y : ℝ) := readProfile (A,b,D,w,y)
    ∃ z : ℝ → ℝ,
      (∀ w, z w ∈ Ioc 0 k ∧
        2*(z w)^4*(A*z w+D*max 0 (z w-w)) = 3*b ∧
        F w (z w) = sInf (F w '' Ioi 0) ∧
        (∀ y > 0, A*(y-z w)^2 ≤ F w y - F w (z w)) ∧
        (∀ y ∈ Ioc 0 k, 5*A*(y-z w)^2 ≤ F w y - F w (z w)) ∧
        (k ≤ w → z w = k) ∧
        (w < k → max 0 w < z w ∧ z w < k)) ∧
      (∀ w₁ w₂, w₁ ≤ w₂ → 0 ≤ z w₂-z w₁ ∧ z w₂-z w₁ ≤ D*(w₂-w₁)/(5*A+D)) ∧
      (∀ L : ℝ, (∀ w₁ w₂, w₁ ≤ w₂ → z w₂-z w₁ ≤ L*(w₂-w₁)) → D/(5*A+D) ≤ L) := by
  intro readProfile A b D hA hb hD k F
  obtain ⟨hk,hBal⟩ : 0 < k ∧ 3*b = 2*A*k^5 := fifth_root_balance hA hb
  choose z hz hStationary using fun w : ℝ => stationarity_exists (w := w) hb hD.le hk hBal
  refine ⟨z, ?_, ?_, ?_⟩
  · intro w
    have hPhase := plateau_and_active hA hD hk hBal (hz w) (hStationary w)
    have hGap (y : ℝ) (hy : 0 < y) : A*(y-z w)^2 ≤ F w y - F w (z w) :=
      centered_profile_strong_gap hb.le hD.le hy (hz w).1 (hStationary w)
    have hLower : F w (z w) ∈ lowerBounds (F w '' Ioi 0) := by
      rintro _ ⟨y,hy,rfl⟩
      exact sub_nonneg.mp ((show 0 ≤ A*(y-z w)^2 by positivity).trans (hGap y hy))
    have hMem : F w (z w) ∈ F w '' Ioi 0 := ⟨z w,(hz w).1,rfl⟩
    have hInf := le_antisymm (le_csInf ⟨_,hMem⟩ hLower) (csInf_le ⟨_,hLower⟩ hMem)
    have hStrong (y : ℝ) (hy : y ∈ Ioc 0 k) :
        5*A*(y-z w)^2 ≤ F w y - F w (z w) := by
      have hPole := inv_cube_tangent_on_scale hb hy.1 (hz w).1 hy.2 (hz w).2 hBal
      have hRadial := mul_nonneg hD.le (pos_part_sq_tangent w y (z w))
      have hRoot : 2*A*z w+2*D*max 0 (z w-w) = 3*b/(z w)^4 := by
        apply (eq_div_iff (pow_ne_zero 4 (hz w).1.ne')).2
        have h := hStationary w
        unfold stationarity at h
        linear_combination h
      have hCancel := congrArg (fun x : ℝ => x * (y-z w)) hRoot
      change 5*A*(y-z w)^2 ≤ centeredProfile A b D w y - centeredProfile A b D w (z w)
      unfold centeredProfile
      linarith only [hPole,hRadial,hCancel]
    exact ⟨hz w,hStationary w,hInf,hGap,hStrong,hPhase.1,hPhase.2⟩
  · intro w₁ w₂ hw
    exact stationary_monotone_lipschitz hA hD hk hBal hw (hz w₁) (hz w₂)
      (hStationary w₁) (hStationary w₂)
  · intro L hL
    exact lipschitz_sharp hA hD hk hBal (fun w => ⟨hz w,hStationary w⟩) hL

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.ProfileHalfGap
