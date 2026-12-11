/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureInnerCurvatureLimit
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/PureInnerCurvatureLimit
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: [mathlib/module/Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas]
   utility: none
   digest: An exact coefficient and minimizing normalized depth for pure inner curvature. -/
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter Topology

noncomputable section

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureInnerCurvatureLimit

/-- The polynomial determining the optimal ratio when only the inner weight is positive. -/
def stationaryPolynomial (r : ℝ) : ℝ :=
  -12 * r ^ 6 + 88 * r ^ 5 - 172 * r ^ 4 + 192 * r ^ 3 - 255 * r ^ 2 + 234 * r - 72

private def stationarySlope (r : ℝ) : ℝ := (3 * r - 4) * (2 * r ^ 2 + 3)

private theorem stationaryPolynomial_eq (r : ℝ) :
    stationaryPolynomial r =
      8 * r ^ 2 * (2 * r - 3) ^ 2
        - 2 * (2 * r ^ 2 - 2 * r + 3) * (2 * r - 3) * stationarySlope r
        + stationarySlope r ^ 2 := by
  unfold stationaryPolynomial stationarySlope
  ring

private theorem stationary_balance {x : ℝ} (hx : 0 < x)
    (h : stationaryPolynomial (2 + x) = 0) :
    208 / x ^ 3 + 750 / x ^ 2 + 929 / x + 416 =
      12 * x + 56 * x ^ 2 + 12 * x ^ 3 := by
  unfold stationaryPolynomial at h
  field_simp [hx.ne']
  nlinarith only [h]

private theorem stationary_root_unique {r s : ℝ} (hr : 2 < r) (hs : 2 < s)
    (hpr : stationaryPolynomial r = 0) (hps : stationaryPolynomial s = 0) : r = s := by
  have no_lt {a b : ℝ} (ha : 2 < a) (hab : a < b)
      (hpa : stationaryPolynomial a = 0) (hpb : stationaryPolynomial b = 0) : False := by
    let x := a - 2
    let y := b - 2
    have hx : 0 < x := sub_pos.mpr ha
    have hxy : x < y := sub_lt_sub_right hab _
    have hy : 0 < y := hx.trans hxy
    have hxa : 2 + x = a := by dsimp [x]; ring
    have hyb : 2 + y = b := by dsimp [y]; ring
    have hxBal := stationary_balance hx (hxa.symm ▸ hpa)
    have hyBal := stationary_balance hy (hyb.symm ▸ hpb)
    have hWeak : 208 / y ^ 3 + 750 / y ^ 2 + 929 / y + 416 ≤
        208 / x ^ 3 + 750 / x ^ 2 + 929 / x + 416 := by
      gcongr
    have hStrict : 12 * x + 56 * x ^ 2 + 12 * x ^ 3 <
        12 * y + 56 * y ^ 2 + 12 * y ^ 3 := by
      gcongr
    rw [hxBal, hyBal] at hWeak
    exact hStrict.not_ge hWeak
  exact le_antisymm (le_of_not_gt (fun h => no_lt hs h hps hpr))
    (le_of_not_gt (fun h => no_lt hr h hpr hps))

private theorem short_ratio_floor {r : ℝ} (hr : 0 < r) (hTwo : r ≤ 2) :
    30 ≤ 4 * (1 + r) ^ 5 / (r ^ 2 * (2 * r ^ 2 - 2 * r + 3)) := by
  have hTrace : 0 < 2 * r ^ 2 - 2 * r + 3 := by nlinarith [sq_nonneg (2 * r - 1)]
  apply (le_div_iff₀ (by positivity)).mpr
  rcases hTwo.eq_or_lt with rfl | hTwo
  · norm_num
  let q := r / (2 - r)
  have hq : 0 < q := div_pos hr (sub_pos.mpr hTwo)
  have hd : 0 < 1 + q := by positivity
  have hRatio : r = 2 * q / (1 + q) := by
    dsimp [q]
    field_simp [sub_ne_zero.mpr hTwo.ne']
    ring
  have hPoly : 4 * (1 + r) ^ 5 - 30 * (r ^ 2 * (2 * r ^ 2 - 2 * r + 3)) =
      (4 + 60 * q + 480 * q ^ 3 + 540 * q ^ 4 + 132 * q ^ 5) / (1 + q) ^ 5 := by
    rw [hRatio]
    field_simp [hd.ne']
    ring
  exact sub_nonneg.mp (hPoly.symm ▸ (by positivity :
    0 ≤ (4 + 60 * q + 480 * q ^ 3 + 540 * q ^ 4 + 132 * q ^ 5) / (1 + q) ^ 5))

private theorem rayleigh_trace_identity (a b d x y : ℝ) :
    (a + d) * (a * x ^ 2 + 2 * b * x * y + d * y ^ 2)
        - (a * d - b ^ 2) * (x ^ 2 + y ^ 2) =
      (a * x + b * y) ^ 2 + (b * x + d * y) ^ 2 := by ring

private theorem trial_quadratic_below_thirty :
    2 * (1 + (5 : ℝ)) ^ 5 / 5 ^ 4 *
        (18 + 2 * (-20) * (21 / 25) + 25 * (21 / 25) ^ 2) <
      30 * (1 + (21 / 25) ^ 2) := by norm_num

private def innerTrace (r : ℝ) : ℝ := 2 * r ^ 2 - 2 * r + 3
private def innerDiscriminant (r : ℝ) : ℝ := innerTrace r ^ 2 - 8 * r ^ 2
private def smallerRoot (r : ℝ) : ℝ := (innerTrace r - Real.sqrt (innerDiscriminant r)) / 2
private def scaleFactor (r : ℝ) : ℝ := 2 * (1 + r) ^ 5 / r ^ 4

private theorem innerDiscriminant_pos {r : ℝ} (hr : 2 < r) :
    0 < innerDiscriminant r := by
  have hr₀ : 0 < r := by linarith
  have hr₁ : 0 < r - 1 := by linarith
  have hb : 0 < r ^ 2 - r := by nlinarith [mul_pos hr₀ hr₁]
  have hId : innerDiscriminant r = (3 - 2 * r) ^ 2 + 4 * (r ^ 2 - r) ^ 2 := by
    unfold innerDiscriminant innerTrace
    ring
  rw [hId]
  positivity

private theorem smallerRoot_characteristic {r : ℝ} (hr : 2 < r) :
    smallerRoot r ^ 2 - innerTrace r * smallerRoot r + 2 * r ^ 2 = 0 := by
  have h := Real.sq_sqrt (innerDiscriminant_pos hr).le
  unfold smallerRoot
  change Real.sqrt (innerDiscriminant r) ^ 2 = innerTrace r ^ 2 - 8 * r ^ 2 at h
  nlinarith only [h]

private theorem stationary_equation {r μ : ℝ} (hr : 2 < r)
    (hCharacteristic : μ ^ 2 - innerTrace r * μ + 2 * r ^ 2 = 0)
    (hDifferentiated : (2 * μ - innerTrace r) * (-(r - 4) / (r * (1 + r)) * μ)
      - (4 * r - 2) * μ + 4 * r = 0) :
    stationarySlope r * μ = 4 * r ^ 2 * (2 * r - 3) := by
  have hr0 : 0 < r := by linarith
  have hr1 : 0 < 1 + r := by positivity
  field_simp [hr0.ne', hr1.ne'] at hDifferentiated
  unfold innerTrace at *
  unfold stationarySlope
  linear_combination -hDifferentiated - (2 * (r - 4)) * hCharacteristic

private theorem stationary_polynomial_of_equation {r μ : ℝ} (hr : 2 < r)
    (hCharacteristic : μ ^ 2 - innerTrace r * μ + 2 * r ^ 2 = 0)
    (hStationary : stationarySlope r * μ = 4 * r ^ 2 * (2 * r - 3)) :
    stationaryPolynomial r = 0 := by
  have hr0 : 0 < r := by linarith
  have hLinear : 0 < 3 * r - 4 := by linarith
  have hD : 0 < stationarySlope r := by unfold stationarySlope; positivity
  have heq : μ = 4 * r ^ 2 * (2 * r - 3) / stationarySlope r :=
    (eq_div_iff hD.ne').2 (by simpa [mul_comm] using hStationary)
  rw [heq] at hCharacteristic
  field_simp [hD.ne'] at hCharacteristic
  have hProduct : 2 * r ^ 2 * stationaryPolynomial r = 0 := by
    rw [stationaryPolynomial_eq]
    unfold innerTrace at hCharacteristic
    linear_combination hCharacteristic
  exact (mul_eq_zero.mp hProduct).resolve_left (by positivity)

private theorem smallerRoot_minForm {r : ℝ} (hr : 2 < r) :
    IsLeast ((fun d : ℝ × ℝ => (r ^ 2 - 2 * r + 3) * d.1 ^ 2
        + 2 * (r - r ^ 2) * d.1 * d.2 + r ^ 2 * d.2 ^ 2) ''
      {d : ℝ × ℝ | d.1 ^ 2 + d.2 ^ 2 = 1}) (smallerRoot r) := by
  let a := r ^ 2 - 2 * r + 3
  let b := r - r ^ 2
  let d := r ^ 2
  let μ := smallerRoot r
  have hb : b < 0 := by
    have hr0 : 0 < r := by linarith
    dsimp [b]
    nlinarith [mul_pos hr0 (show 0 < r - 1 by linarith)]
  have hDisc : innerDiscriminant r = (a - d) ^ 2 + 4 * b ^ 2 := by
    unfold innerDiscriminant innerTrace
    dsimp [a,b,d]
    ring
  have haμ : 0 < a - μ := by
    have hT : innerTrace r = a + d := by unfold innerTrace; dsimp [a,d]; ring
    dsimp only [μ, smallerRoot]
    rw [hT]
    have hSq : Real.sqrt (innerDiscriminant r) ^ 2 = innerDiscriminant r :=
      Real.sq_sqrt (innerDiscriminant_pos hr).le
    by_contra! hn
    have hNeg : Real.sqrt (innerDiscriminant r) ≤ d - a := by linarith
    have hSqrt0 := Real.sqrt_nonneg (innerDiscriminant r)
    have hSquared := pow_le_pow_left₀ hSqrt0 hNeg 2
    rw [hSq, hDisc] at hSquared
    nlinarith [sq_pos_of_ne_zero hb.ne]
  have hDet : (a - μ) * (d - μ) = b ^ 2 := by
    have h := smallerRoot_characteristic hr
    unfold innerTrace at h
    change μ ^ 2 - (2 * r ^ 2 - 2 * r + 3) * μ + 2 * r ^ 2 = 0 at h
    dsimp only [a,b,d]
    nlinarith only [h]
  have hSquare (x y : ℝ) :
      (a - μ) * (a * x ^ 2 + 2 * b * x * y + d * y ^ 2 - μ * (x ^ 2 + y ^ 2)) =
        ((a - μ) * x + b * y) ^ 2 := by
    linear_combination y ^ 2 * hDet
  let R := Real.sqrt (b ^ 2 + (a - μ) ^ 2)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR₂ : R ^ 2 = b ^ 2 + (a - μ) ^ 2 := Real.sq_sqrt (by positivity)
  have hUnit : (b / R) ^ 2 + (-(a - μ) / R) ^ 2 = 1 := by
    field_simp [hR.ne']
    nlinarith only [hR₂]
  refine ⟨⟨(b / R, -(a - μ) / R), hUnit, ?_⟩, ?_⟩
  · change a * (b / R) ^ 2 + 2 * b * (b / R) * (-(a - μ) / R) +
      d * (-(a - μ) / R) ^ 2 = μ
    have h := hSquare (b / R) (-(a - μ) / R)
    have hCancel : (a - μ) * (b / R) + b * (-(a - μ) / R) = 0 := by ring
    rw [hUnit, hCancel, zero_pow (by decide), mul_one] at h
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left haμ.ne')
  · rintro _ ⟨⟨x,y⟩, hxy, rfl⟩
    change x ^ 2 + y ^ 2 = 1 at hxy
    change μ ≤ a * x ^ 2 + 2 * b * x * y + d * y ^ 2
    have h := hSquare x y
    rw [hxy, mul_one] at h
    exact sub_nonneg.mp (nonneg_of_mul_nonneg_right
      (h.symm ▸ sq_nonneg ((a - μ) * x + b * y)) haμ)

private theorem smallerRoot_differentiableAt {r : ℝ} (hr : 2 < r) :
    DifferentiableAt ℝ smallerRoot r := by
  have hTrace : DifferentiableAt ℝ innerTrace r := by unfold innerTrace; fun_prop
  have hDisc : DifferentiableAt ℝ innerDiscriminant r := by unfold innerDiscriminant innerTrace; fun_prop
  exact (hTrace.sub (hDisc.sqrt (innerDiscriminant_pos hr).ne')).div_const 2

private theorem scaleFactor_derivative {r : ℝ} (hr : 2 < r) :
    HasDerivAt scaleFactor (scaleFactor r * ((r - 4) / (r * (1 + r)))) r := by
  have hr₀ : 0 < r := by linarith
  have hr₁ : 0 < 1 + r := by positivity
  have h₁ := ((hasDerivAt_id r).const_add 1).pow 5 |>.const_mul 2
  have h₂ := (hasDerivAt_id r).pow 4
  convert h₁.div h₂ (pow_ne_zero 4 hr₀.ne') using 1
  · rfl
  · unfold scaleFactor
    simp only [id_eq, mul_one]
    norm_num
    field_simp [hr₀.ne', hr₁.ne']
    ring

private theorem stationarySlope_of_local_min {r : ℝ} (hr : 2 < r)
    (hMin : IsLocalMin (fun t => scaleFactor t * smallerRoot t) r) :
    stationarySlope r * smallerRoot r = 4 * r ^ 2 * (2 * r - 3) := by
  have hNear : ∀ᶠ t in 𝓝 r, 2 < t := Ioi_mem_nhds hr
  have hChar : (fun t => smallerRoot t ^ 2 - innerTrace t * smallerRoot t + 2 * t ^ 2) =ᶠ[𝓝 r]
      (fun _ => 0) :=
    hNear.mono (fun _ ht => smallerRoot_characteristic ht)
  have hMu := (smallerRoot_differentiableAt hr).hasDerivAt
  have hK := scaleFactor_derivative hr
  have hProd := (hK.mul hMu).deriv
  change deriv (fun t => scaleFactor t * smallerRoot t) r = _ at hProd
  rw [hMin.deriv_eq_zero] at hProd
  have hKpos : 0 < scaleFactor r := by
    have h : 0 < r := by linarith
    unfold scaleFactor
    positivity
  have hMu' : deriv smallerRoot r = -((r - 4) / (r * (1 + r))) * smallerRoot r := by
    have h : scaleFactor r * (((r - 4) / (r * (1 + r))) * smallerRoot r + deriv smallerRoot r) = 0 := by
      rw [mul_add, ← mul_assoc, ← hProd]
    linarith only [(mul_eq_zero.mp h).resolve_left hKpos.ne']
  have hT : HasDerivAt innerTrace (4 * r - 2) r := by
    have h := ((hasDerivAt_id r).pow 2 |>.const_mul 2).sub ((hasDerivAt_id r).const_mul 2)
    convert h.add_const 3 using 1
    · rfl
    · norm_num [id_eq]
      ring
  have hQuad := ((hasDerivAt_id r).pow 2).const_mul 2
  have hChar' := ((hMu.pow 2).sub (hT.mul hMu) |>.add hQuad).deriv
  change deriv (fun t => smallerRoot t ^ 2 - innerTrace t * smallerRoot t + 2 * t ^ 2) r = _ at hChar'
  rw [hChar.deriv_eq, deriv_const] at hChar'
  simp only [id_eq, mul_one] at hChar'
  norm_num at hChar'
  apply stationary_equation hr (smallerRoot_characteristic hr)
  rw [hMu'] at hChar'
  linear_combination -hChar'

private theorem affine_inv_deriv (a x t : ℝ) (h : a + t * x ≠ 0) :
    HasDerivAt (fun t => (a + t * x)⁻¹) (-x * ((a + t * x)⁻¹) ^ 2) t := by
  have hA : HasDerivAt (fun t => a + t * x) x t := by
    simpa using ((hasDerivAt_id t).mul_const x).const_add a
  convert hA.inv h using 1
  simp [div_eq_mul_inv, inv_pow]

private theorem inner_line_hessian {u g : ℝ} (hu : 0 < u) (hg : 0 < g) (x η : ℝ) :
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

private def innerCost (z : ℝ × ℝ) : ℝ := 1 / (z.1 ^ 2 * (z.2 - z.1))

private theorem innerHessian_at_ratio {r : ℝ} (hr : 0 < r) (h : ℝ × ℝ) :
    iteratedDeriv 2 (fun t : ℝ => innerCost (t • h + (r / (1 + r), 1))) 0 =
      scaleFactor r * ((r ^ 2 - 2 * r + 3) * h.1 ^ 2 +
        2 * (r - r ^ 2) * h.1 * h.2 + r ^ 2 * h.2 ^ 2) := by
  let u := r / (1 + r)
  let g := 1 - u
  have hr₁ : 0 < 1 + r := by positivity
  have hu : 0 < u := by dsimp [u]; positivity
  have hg : 0 < g := sub_pos.mpr ((div_lt_one hr₁).mpr (by linarith))
  have hFunc : (fun t : ℝ => innerCost (t • h + (u, 1))) =
      fun t => ((u + t * h.1)⁻¹) ^ 2 * (g + t * (h.2 - h.1))⁻¹ := by
    funext t
    unfold innerCost
    change 1 / ((t * h.1 + u) ^ 2 * ((t * h.2 + 1) - (t * h.1 + u))) = _
    have hGap : (t * h.2 + 1) - (t * h.1 + u) = g + t * (h.2 - h.1) := by
      dsimp [g]
      ring
    rw [hGap, one_div, mul_inv, ← inv_pow, add_comm (t * h.1)]
  change iteratedDeriv 2 (fun t : ℝ => innerCost (t • h + (u, 1))) 0 = _
  rw [hFunc, inner_line_hessian hu hg]
  have hg' : g = 1 / (1 + r) := by
    dsimp [g,u]
    field_simp [hr₁.ne']
    ring
  rw [hg']
  unfold scaleFactor
  dsimp [u]
  field_simp [hr.ne', hr₁.ne']
  ring

private def directionSphere : Set (ℝ × ℝ) := {h | h.1 ^ 2 + h.2 ^ 2 = 1}

private def innerQuadratic (r : ℝ) (h : ℝ × ℝ) : ℝ :=
  (r ^ 2 - 2 * r + 3) * h.1 ^ 2 + 2 * (r - r ^ 2) * h.1 * h.2 + r ^ 2 * h.2 ^ 2

private def innerRayleigh (q : ℝ × (ℝ × ℝ)) : ℝ := scaleFactor q.1 * innerQuadratic q.1 q.2

private theorem innerRayleigh_ge_thirty {r : ℝ} (hr : 0 < r) (hTwo : r ≤ 2)
    {h : ℝ × ℝ} (hh : h ∈ directionSphere) : 30 ≤ innerRayleigh (r,h) := by
  have hT : 0 < innerTrace r := by unfold innerTrace; nlinarith [sq_nonneg (2 * r - 1)]
  have hK : 0 ≤ scaleFactor r := by unfold scaleFactor; positivity
  have hId := rayleigh_trace_identity (r ^ 2 - 2 * r + 3) (r - r ^ 2) (r ^ 2) h.1 h.2
  change h.1 ^ 2 + h.2 ^ 2 = 1 at hh
  rw [hh, mul_one] at hId
  have hDet : (r ^ 2 - 2 * r + 3) * r ^ 2 - (r - r ^ 2) ^ 2 = 2 * r ^ 2 := by ring
  rw [hDet] at hId
  have hq : 2 * r ^ 2 / innerTrace r ≤ innerQuadratic r h := by
    apply (div_le_iff₀ hT).mpr
    unfold innerTrace innerQuadratic
    nlinarith only [hId, sq_nonneg ((r ^ 2 - 2 * r + 3) * h.1 + (r - r ^ 2) * h.2),
      sq_nonneg ((r - r ^ 2) * h.1 + r ^ 2 * h.2)]
  calc
    _ ≤ 4 * (1 + r) ^ 5 / (r ^ 2 * (2 * r ^ 2 - 2 * r + 3)) := short_ratio_floor hr hTwo
    _ = scaleFactor r * (2 * r ^ 2 / innerTrace r) := by
      unfold scaleFactor
      change _ = _ * (2 * r ^ 2 / (2 * r ^ 2 - 2 * r + 3))
      field_simp [hr.ne']
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hq hK

private theorem exists_trial_below_thirty :
    ∃ h ∈ directionSphere, innerRayleigh (5,h) < 30 := by
  let R := Real.sqrt (1 + (21 / 25 : ℝ) ^ 2)
  have hR : 0 < R := Real.sqrt_pos.mpr (by positivity)
  have hR₂ : R ^ 2 = 1 + (21 / 25 : ℝ) ^ 2 := Real.sq_sqrt (by positivity)
  let h : ℝ × ℝ := (1 / R, (21 / 25) / R)
  have hUnit : h ∈ directionSphere := by
    change (1 / R) ^ 2 + ((21 / 25) / R) ^ 2 = 1
    field_simp [hR.ne']
    nlinarith only [hR₂]
  refine ⟨h, hUnit, ?_⟩
  have hEq : innerRayleigh (5,h) =
      (scaleFactor 5 * (18 + 2 * (-20) * (21 / 25) + 25 * (21 / 25) ^ 2)) / R ^ 2 := by
    unfold innerRayleigh innerQuadratic
    dsimp only [h]
    field_simp [hR.ne']
    ring
  rw [hEq]
  apply (div_lt_iff₀ (sq_pos_of_pos hR)).mpr
  rw [hR₂]
  exact trial_quadratic_below_thirty

private theorem exact_minimum_of_inner_rayleigh {L : ℝ}
    (hMin : IsLeast (innerRayleigh '' (Ioi 0 ×ˢ directionSphere)) L)
    {r : ℝ} {h : ℝ × ℝ} (hr : 0 < r) (hh : h ∈ directionSphere)
    (hEq : innerRayleigh (r, h) = L) :
    2 < r ∧ stationaryPolynomial r = 0 ∧
      L = 8 * (1 + r) ^ 5 * (2 * r - 3) / (r ^ 2 * stationarySlope r) := by
  obtain ⟨q, hq, hTrial⟩ := exists_trial_below_thirty
  have hUnder : L < 30 := (hMin.2 ⟨(5,q), ⟨by norm_num,hq⟩, rfl⟩).trans_lt hTrial
  have hr₂ : 2 < r := lt_of_not_ge (fun hr₂ => hUnder.not_ge
    ((innerRayleigh_ge_thirty hr hr₂ hh).trans_eq hEq))
  have hLeast (s : ℝ) (hs : 2 < s) (v : ℝ × ℝ) (hv : v ∈ directionSphere) :
      smallerRoot s ≤ innerQuadratic s v :=
    (smallerRoot_minForm hs).2 ⟨v,hv,rfl⟩
  have hAt (s : ℝ) (hs : 2 < s) : ∃ v ∈ directionSphere, innerQuadratic s v = smallerRoot s :=
    (smallerRoot_minForm hs).1
  have hScale (s : ℝ) (hs : 0 < s) : 0 ≤ scaleFactor s := by unfold scaleFactor; positivity
  have hB (s : ℝ) (hs : 2 < s) : L ≤ scaleFactor s * smallerRoot s := by
    obtain ⟨v,hv,he⟩ := hAt s hs
    have hs₀ : s ∈ Ioi (0 : ℝ) := zero_lt_two.trans hs
    exact (hMin.2 ⟨(s,v), ⟨hs₀,hv⟩, rfl⟩).trans_eq (congrArg (scaleFactor s * ·) he)
  have hSharp : L = scaleFactor r * smallerRoot r :=
    le_antisymm (hB r hr₂) ((mul_le_mul_of_nonneg_left (hLeast r hr₂ h hh) (hScale r hr)).trans_eq hEq)
  have hLocal : IsLocalMin (fun s => scaleFactor s * smallerRoot s) r := by
    have hNear : ∀ᶠ s in 𝓝 r, 2 < s := Ioi_mem_nhds hr₂
    exact hNear.mono (fun s hs => hSharp.symm.le.trans (hB s hs))
  have hSlope := stationarySlope_of_local_min hr₂ hLocal
  have hP := stationary_polynomial_of_equation hr₂ (smallerRoot_characteristic hr₂) hSlope
  have hD : 0 < stationarySlope r := by
    have hLin : 0 < 3 * r - 4 := by linarith
    unfold stationarySlope
    positivity
  have hSmall : smallerRoot r = 4 * r ^ 2 * (2 * r - 3) / stationarySlope r :=
    (eq_div_iff hD.ne').2 (by simpa [mul_comm] using hSlope)
  refine ⟨hr₂, hP, ?_⟩
  rw [hSharp, hSmall]
  unfold scaleFactor
  field_simp [(show 0 < r from hr).ne', hD.ne']
  ring

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition (depthTriangle transformedCost)

private theorem capEdge_trial {r : ℝ} (hr : 0 < r) {h : ℝ × ℝ} (hh : h ∈ directionSphere) :
    (((r / (1 + r),1),h) : (ℝ × ℝ) × (ℝ × ℝ)) ∈ capEdgeUnitDirections := by
  have h1 : 0 < 1 + r := by positivity
  exact ⟨⟨⟨div_pos hr h1, (div_lt_one h1).mpr (by linarith), le_rfl⟩, hh⟩, rfl⟩

private theorem capEdge_value_at_ratio {β r : ℝ} (hr : 0 < r) (h : ℝ × ℝ) :
    lineHessian (limitingCost 0 β 0) (r / (1 + r), 1) h = β * innerRayleigh (r,h) := by
  have hCost : limitingCost 0 β 0 = fun p => β * innerCost p := by
    funext p
    unfold limitingCost innerCost
    simp [div_eq_mul_inv]
  unfold lineHessian
  rw [hCost, iteratedDeriv_const_mul_field, innerHessian_at_ratio hr]
  rfl

private theorem capEdge_ratio {q : (ℝ × ℝ) × (ℝ × ℝ)} (hq : q ∈ capEdgeUnitDirections) :
    ∃ r > 0, q.1 = (r / (1 + r), 1) := by
  let u := q.1.1
  have hu : 0 < u := hq.1.1.1
  have hu₁ : u < 1 := hq.1.1.2.1.trans_le hq.1.1.2.2
  let r := u / (1 - u)
  have hr : 0 < r := div_pos hu (sub_pos.mpr hu₁)
  refine ⟨r, hr, Prod.ext ?_ hq.2⟩
  change u = r / (1 + r)
  have h₁ : 1 + r ≠ 0 := by positivity
  dsimp [r] at h₁ ⊢
  field_simp [sub_ne_zero.mpr hu₁.ne', h₁]
  ring

/-- The exact small-cap curvature coefficient when only the inner weight is positive. -/
theorem pure_inner_curvature_limit :
    let readCost := fun input : ℝ × (ℝ × ℝ) => transformedCost 0 input.1 0 input.2
    ∀ {β : ℝ}, 0 < β →
    ∃ r : ℝ, 2 < r ∧ stationaryPolynomial r = 0 ∧
      (∀ s > 2, stationaryPolynomial s = 0 → s = r) ∧
      let L := β * (8 * (1 + r) ^ 5 * (2 * r - 3) / (r ^ 2 * ((3 * r - 4) * (2 * r ^ 2 + 3))))
      IsLeast ((fun p => lineHessian (limitingCost 0 β 0) p.1 p.2) '' cappedUnitDirections) L ∧
      (∀ p ∈ cappedUnitDirections, lineHessian (limitingCost 0 β 0) p.1 p.2 = L →
        p.1 = (r / (1 + r), 1)) ∧
      Tendsto (fun c : ℝ => c ^ 5 * sSup {m | ConvexOn ℝ (depthTriangle c)
        (fun z => readCost (β, z) - m / 2 * (z.1 ^ 2 + z.2 ^ 2))}) (𝓝[>] 0) (𝓝 L) := by
  intro readCost β hβ
  obtain ⟨L, _, hMinimum, hInterior, hLimit⟩ :=
    weighted_capped_curvature_limit (α := 0) (β := β) (γ := 0) le_rfl hβ le_rfl
  have hAt {q : (ℝ × ℝ) × (ℝ × ℝ)} (hq : q ∈ capEdgeUnitDirections)
      (hValue : lineHessian (limitingCost 0 β 0) q.1 q.2 = L) :
      ∃ r > 0, q.1 = (r / (1 + r), 1) ∧ innerRayleigh (r, q.2) = L / β := by
    obtain ⟨r, hr, hrEq⟩ := capEdge_ratio hq
    have hEq := capEdge_value_at_ratio (β := β) hr q.2
    rw [← hrEq, hValue] at hEq
    exact ⟨r, hr, hrEq, (eq_div_iff hβ.ne').2 (by simpa [mul_comm] using hEq.symm)⟩
  obtain ⟨p, hp, hpValue⟩ := hMinimum.1
  obtain ⟨r, hr, hrDepth, hrValue⟩ := hAt hp hpValue
  have hRayleigh : IsLeast (innerRayleigh '' (Ioi 0 ×ˢ directionSphere)) (L / β) := by
    refine ⟨⟨(r, p.2), ⟨hr, hp.1.2⟩, hrValue⟩, ?_⟩
    rintro _ ⟨⟨s, h⟩, ⟨hs, hh⟩, rfl⟩
    have hBound := hMinimum.2 ⟨_, capEdge_trial hs hh, rfl⟩
    change L ≤ lineHessian (limitingCost 0 β 0) (s / (1 + s), 1) h at hBound
    rw [capEdge_value_at_ratio hs] at hBound
    exact (div_le_iff₀ hβ).2 (by simpa [mul_comm] using hBound)
  obtain ⟨hr₂, hRoot, hValue⟩ := exact_minimum_of_inner_rayleigh hRayleigh hr hp.1.2 hrValue
  have hCoeff : L = β * (8 * (1 + r) ^ 5 * (2 * r - 3) / (r ^ 2 * stationarySlope r)) := by
    simpa [mul_comm] using (div_eq_iff hβ.ne').mp hValue
  have hResult :
      IsLeast ((fun p => lineHessian (limitingCost 0 β 0) p.1 p.2) '' cappedUnitDirections) L ∧
      (∀ p ∈ cappedUnitDirections, lineHessian (limitingCost 0 β 0) p.1 p.2 = L →
        p.1 = (r / (1 + r), 1)) ∧
      Tendsto (fun c : ℝ => c ^ 5 * sSup {m | ConvexOn ℝ (depthTriangle c)
        (fun z => readCost (β, z) - m / 2 * (z.1 ^ 2 + z.2 ^ 2))}) (𝓝[>] 0) (𝓝 L) := by
    refine ⟨⟨⟨p, hp.1, hpValue⟩, ?_⟩, ?_, hLimit⟩
    · rintro _ ⟨q, hq, rfl⟩
      change L ≤ lineHessian (limitingCost 0 β 0) q.1 q.2
      by_cases hv : q.1.2 < 1
      · exact (hInterior q hq hv).le
      · exact hMinimum.2 ⟨q, ⟨hq, hq.1.2.2.eq_of_not_lt hv⟩, rfl⟩
    · intro q hq hqValue
      have hv : q.1.2 = 1 := hq.1.2.2.eq_of_not_lt fun hBelow =>
        (hInterior q hq hBelow).ne' hqValue
      obtain ⟨s, hs, hsDepth, hsValue⟩ := hAt ⟨hq, hv⟩ hqValue
      obtain ⟨hs₂, hsRoot, _⟩ := exact_minimum_of_inner_rayleigh hRayleigh hs hq.2 hsValue
      simpa only [stationary_root_unique hs₂ hr₂ hsRoot hRoot] using hsDepth
  refine ⟨r, hr₂, hRoot, fun s hs hRoot' => stationary_root_unique hs hr₂ hRoot' hRoot, ?_⟩
  dsimp only
  simpa only [hCoeff, stationarySlope] using hResult

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.PureInnerCurvatureLimit
