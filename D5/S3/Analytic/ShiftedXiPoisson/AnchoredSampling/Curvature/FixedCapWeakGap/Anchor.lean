/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/FixedCapWeakGap/Anchor
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Uniform anchor Hessian bounds and the critical radial expansion. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
import Mathlib.Analysis.Calculus.Deriv.Slope

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial PureAnchorCurvatureLimit WeightedCappedLimit

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open FixedCapAnchorRadial WeightedCappedLimit

open private normalized_anchor_hessian_formula hessianQuadraticNumerator mixedEntry from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial
  (meanEntry gapEntry)

noncomputable def D (c m g : ℝ) :=
  m^5*(1-c*m)^3*(1-(g/m)^2)^4

noncomputable def meanDiagonal (c m g : ℝ) := meanEntry (c*m) (g/m) / (2 * D c m g)
noncomputable def gapDiagonal (c m g : ℝ) := gapEntry (c*m) (g/m) / (2 * D c m g)

noncomputable def gapCoefficient (c m g : ℝ) : ℝ :=
  let x := c*m
  let t := g/m
  let p := 6*x^2-7*x+8
  (60*x^2-66*x+72+(6*x^2-3*x-6*p)*t^2+4*p*t^4-p*t^6) /
    (2*m^7*(1-x)*(1-t^2)^4)

private noncomputable def mixedCoefficient (c m g : ℝ) : ℝ :=
  let x := c*m
  let t := g/m
  (-anchorRadialNumerator x + (24*x^3-42*x^2+20*x-8)*t^2-x^2*t^4) /
    (2*m^6*(1-x)^2*(1-t^2)^4)

private theorem gap_decomposition {c m g : ℝ} (hm : 0 < m)
    (hcm : c*m < 1) (hg : (g/m)^2 < 1) :
    gapDiagonal c m g = diagonalCurvature c m+g^2*gapCoefficient c m g := by
  have hscale : m*(g/m) = g := by field_simp [hm.ne']
  rw [← show (m*(g/m))^2 = g^2 by rw [hscale]]
  unfold gapDiagonal diagonalCurvature gapEntry D gapCoefficient
  generalize (g/m) = t at hg ⊢
  field_simp [hm.ne', (sub_pos.mpr hcm).ne', (sub_pos.mpr hg).ne']
  ring

private theorem mixed_decomposition {c m g : ℝ} (hm : 0 < m)
    (hcm : c*m < 1) (_hg : (g/m)^2 < 1) :
    mixedEntry (c*m) (g/m) / (2 * D c m g) = g*mixedCoefficient c m g := by
  unfold mixedEntry mixedCoefficient anchorRadialNumerator D
  field_simp [hm.ne', (sub_pos.mpr hcm).ne', (sub_pos.mpr _hg).ne']
  ring

theorem gap_coefficient_at_zero {c m : ℝ} (hm : 0 < m) (hcm : c*m < 1) :
    gapCoefficient c m 0 = (30*(c*m)^2-33*c*m+36)/((1-c*m)*m^7) := by
  unfold gapCoefficient
  simp only [zero_div,zero_pow (by decide : (2:ℕ) ≠ 0),zero_pow (by decide : (4:ℕ) ≠ 0),
    zero_pow (by decide : (6:ℕ) ≠ 0),mul_zero,add_zero,sub_zero,one_pow,mul_one]
  field_simp [hm.ne', (sub_pos.mpr hcm).ne']
  ring

private theorem mixed_coefficient_at_root {c m : ℝ} (hroot : anchorRadialNumerator (c*m)=0) :
    mixedCoefficient c m 0 = 0 := by simp [mixedCoefficient,hroot]

private theorem rayleigh_lower {A B W a b : ℝ} (h : W < A) (hu : a^2+b^2=1) :
    W-B^2/(A-W) ≤ A*a^2+2*B*a*b+W*b^2 := by
  have hd : 0 < A-W := sub_pos.mpr h
  have hmul : (W - (A*a^2+2*B*a*b+W*b^2))*(A-W) ≤ B^2 := by
    nlinarith only [sq_nonneg ((A-W)*a+B*b), sq_nonneg (B*a),
      congrArg (fun v => (W*(A-W)-B^2)*v) hu]
  have hdiv := (le_div_iff₀ hd).mpr hmul
  linarith only [hdiv]

private theorem anchor_hessian_lower_by_schur {c m g : ℝ} {d : ℝ × ℝ} (hm : 0 < m)
    (hcm : c*m < 1) (hmg : |g| < m) (hGap : gapDiagonal c m g < meanDiagonal c m g)
    (hd : euclideanSquare d = 1) :
    diagonalCurvature c m +
      g^2 * (gapCoefficient c m g -
        (mixedCoefficient c m g)^2/(meanDiagonal c m g-gapDiagonal c m g)) ≤
    lineHessian (normalizeCost 1 0 0 c) (m-g,m+g) d := by
  let a := (d.1+d.2)/2
  let b := (d.2-d.1)/2
  let k := Real.sqrt 2
  have hk : k^2=2 := Real.sq_sqrt (by norm_num)
  have hu : (k*a)^2+(k*b)^2=1 := by
    rw [mul_pow,mul_pow,hk]
    unfold euclideanSquare at hd
    dsimp [a,b]
    nlinarith only [hd]
  have hdRep : (a-b,a+b)=d := by
    apply Prod.ext <;> dsimp [a,b] <;> ring
  have hSquare : (g/m)^2 < 1 := by
    rw [← sq_abs (g/m), ← one_pow (n := 2)]
    apply (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mpr
    rwa [abs_div,abs_of_pos hm,div_lt_one hm]
  have hEq := normalized_anchor_hessian_formula c m g a b hm hmg hcm
  rw [hdRep] at hEq
  let A := meanDiagonal c m g
  let B := g*mixedCoefficient c m g
  let W := gapDiagonal c m g
  have hRep : A*(k*a)^2+2*B*(k*a)*(k*b)+W*(k*b)^2 =
      lineHessian (normalizeCost 1 0 0 c) (m-g,m+g) d := by
    rw [hEq,hessianQuadraticNumerator,mul_pow,mul_pow,hk]
    have hkTerm : 2*B*(k*a)*(k*b)=4*B*a*b := by
      linear_combination 2*B*a*b*hk
    rw [hkTerm]
    dsimp [A,B,W,meanDiagonal,gapDiagonal]
    rw [← mixed_decomposition hm hcm hSquare]
    have hDen : D c m g ≠ 0 := by unfold D; positivity
    rw [← show D c m g = m^5*(1-c*m)^3*(1-(g/m)^2)^4 by rfl]
    generalize D c m g = denom at hDen ⊢
    field_simp [hDen]
    ring
  rw [← hRep]
  convert rayleigh_lower (B := B) (a := k*a) (b := k*b) hGap hu using 1
  dsimp [A,B,W]
  rw [gap_decomposition hm hcm hSquare]
  ring


open Set Filter Topology

private theorem diagonals_at_zero_gap {c m : ℝ} (hm : 0 < m) (hcm : c*m < 1) :
    gapDiagonal c m 0 < meanDiagonal c m 0 := by
  have hNum : gapEntry (c*m) 0 < meanEntry (c*m) 0 := by
    let x := c*m
    change gapEntry x 0 < meanEntry x 0
    have hCube : 0 ≤ (1-x)^3 := pow_nonneg (sub_nonneg.mpr hcm.le) _
    norm_num [gapEntry,meanEntry]
    nlinarith only [hCube,sq_nonneg (1-x-15/46)]
  have hDen : 0 < 2*D c m 0 := by
    simp [D, hm, sub_pos.mpr hcm]
  simpa only [gapDiagonal,meanDiagonal,zero_div] using div_lt_div_of_pos_right hNum hDen

private theorem continuous_quotients_of_entries {c m : ℝ} (hm : 0 < m) (hcm : c*m < 1) :
    ContinuousAt (fun p : ℝ × ℝ => meanDiagonal c p.1 p.2) (m,0) ∧
      ContinuousAt (fun p : ℝ × ℝ => gapDiagonal c p.1 p.2) (m,0) ∧
      ContinuousAt (fun p : ℝ × ℝ => gapCoefficient c p.1 p.2) (m,0) ∧
      ContinuousAt (fun p : ℝ × ℝ => mixedCoefficient c p.1 p.2) (m,0) := by
  have hM : m ≠ 0 := hm.ne'
  have hX : 1-c*m ≠ 0 := (sub_pos.mpr hcm).ne'
  have hS : 1-((0:ℝ)/m)^2 ≠ 0 := by norm_num
  refine ⟨?_,?_,?_,?_⟩
  · unfold meanDiagonal D meanEntry
    fun_prop (disch := first | assumption | positivity | simp [hM,hX])
  · unfold gapDiagonal D gapEntry
    fun_prop (disch := first | assumption | positivity | simp [hM,hX])
  · dsimp only [gapCoefficient]
    fun_prop (disch := first | assumption | positivity | simp [hM,hX])
  · dsimp only [mixedCoefficient,anchorRadialNumerator]
    fun_prop (disch := first | assumption | positivity | simp [hM,hX])

private theorem critical_anchor_uniform_lower {c m K : ℝ} (hm : 0 < m)
    (hcm : c*m < 1) (hRoot : anchorRadialNumerator (c*m)=0)
    (hK : K < (30*(c*m)^2-33*c*m+36)/((1-c*m)*m^7)) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 (m,0),
      ∀ d : ℝ × ℝ, euclideanSquare d = 1 →
        diagonalCurvature c p.1 + K*p.2^2 ≤
          lineHessian (normalizeCost 1 0 0 c) (p.1-p.2,p.1+p.2) d := by
  obtain ⟨hA,hW,hGap,hB⟩ := continuous_quotients_of_entries hm hcm
  have hDiff := hA.sub hW
  have hD := diagonals_at_zero_gap hm hcm
  let L := fun p : ℝ × ℝ => gapCoefficient c p.1 p.2 -
    (mixedCoefficient c p.1 p.2)^2/(meanDiagonal c p.1 p.2-gapDiagonal c p.1 p.2)
  have hCont : ContinuousAt L (m,0) :=
    hGap.sub ((hB.pow 2).div hDiff (sub_pos.mpr hD).ne')
  have hAt : K < L (m,0) := by
    simpa [L,mixed_coefficient_at_root hRoot,gap_coefficient_at_zero hm hcm] using hK
  have hM : ContinuousAt (fun p : ℝ × ℝ => p.1) (m,0) := continuous_fst.continuousAt
  have hC : ContinuousAt (fun p : ℝ × ℝ => c*p.1) (m,0) := by fun_prop
  have hAbs : ContinuousAt (fun p : ℝ × ℝ => |p.2|-p.1) (m,0) := by fun_prop
  have hAbs0 : |(m,(0:ℝ)).2|-(m,(0:ℝ)).1 < 0 := by simpa using hm
  filter_upwards [hCont.eventually (Ioi_mem_nhds hAt),
    hDiff.eventually (Ioi_mem_nhds (sub_pos.mpr hD)), hM.eventually (Ioi_mem_nhds hm),
    hC.eventually (Iio_mem_nhds hcm), hAbs.eventually (Iio_mem_nhds hAbs0)] with p hL hPos hP hCP hGP d hd
  have hBase := anchor_hessian_lower_by_schur (c := c) (g := p.2) hP hCP
    (sub_neg.mp hGP) (sub_pos.mp hPos) hd
  have hScale := mul_le_mul_of_nonneg_left (le_of_lt hL) (sq_nonneg p.2)
  linarith only [hScale, hBase]


open private diagonalCurvature_deriv anchorRadialNumerator_strictAnti from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapAnchorRadial

private noncomputable def subcriticalSlope (c : ℝ) : ℝ :=
  anchorRadialNumerator c/(2*(1-c)^2)

private theorem subcriticalSlope_pos {rho c : ℝ} (hc : c ∈ Ioo 0 1) (hSub : c < rho)
    (hRoot : anchorRadialNumerator rho=0) : 0 < subcriticalSlope c := by
  have h := anchorRadialNumerator_strictAnti hSub
  rw [hRoot] at h
  unfold subcriticalSlope
  exact div_pos h (mul_pos (by norm_num) (pow_pos (sub_pos.mpr hc.2) _))

private theorem subcritical_slope_limit {c : ℝ} (hc : c ∈ Ioo 0 1) :
    Tendsto (fun y : ℝ => (diagonalCurvature c y-diagonalCurvature c 1)/(1-y))
      (𝓝[≠] (1 : ℝ)) (𝓝 (subcriticalSlope c)) := by
  have hDeriv := diagonalCurvature_deriv (c := c) (m := 1) zero_lt_one (by simpa using hc.2)
  have h := hDeriv.tendsto_slope.neg
  have hFn (y : ℝ) : -(slope (diagonalCurvature c) 1 y) =
      (diagonalCurvature c y-diagonalCurvature c 1)/(1-y) := by
    rw [slope_def_field, ← div_neg]
    congr 1
    ring
  simp only [hFn,mul_one,one_pow,neg_div,neg_neg] at h
  exact h

private theorem subcritical_anchor_uniform_lower {c rho a : ℝ} (hc : c ∈ Ioo 0 1)
    (hSub : c < rho) (hRoot : anchorRadialNumerator rho=0) (ha : a < subcriticalSlope c) :
    ∀ᶠ p : ℝ × ℝ in 𝓝 ((1 : ℝ),0),
      0 < p.2 → p.1+p.2 ≤ 1 →
      ∀ d : ℝ × ℝ, euclideanSquare d=1 →
        diagonalCurvature c 1 + a*p.2 ≤
          lineHessian (normalizeCost 1 0 0 c) (p.1-p.2,p.1+p.2) d := by
  obtain ⟨hA,hW,hGap,hB⟩ := continuous_quotients_of_entries (m := 1) zero_lt_one
    (show c*1 < 1 by simpa using hc.2)
  have hDiff := hA.sub hW
  have hD := diagonals_at_zero_gap (m := 1) zero_lt_one (show c*1 < 1 by simpa using hc.2)
  let L := fun p : ℝ × ℝ => gapCoefficient c p.1 p.2 -
    (mixedCoefficient c p.1 p.2)^2/(meanDiagonal c p.1 p.2-gapDiagonal c p.1 p.2)
  have hCont : ContinuousAt L ((1 : ℝ),0) :=
    hGap.sub ((hB.pow 2).div hDiff (sub_pos.mpr hD).ne')
  have hSlope := subcriticalSlope_pos hc hSub hRoot
  let b := (max 0 a+subcriticalSlope c)/2
  have hb : b < subcriticalSlope c := by
    dsimp [b]
    linarith only [max_lt hSlope ha]
  have hab : a < b := by dsimp [b]; linarith [le_max_right 0 a]
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hRadial : ∀ᶠ y : ℝ in 𝓝 (1 : ℝ), y ≠ 1 →
    b < (diagonalCurvature c y-diagonalCurvature c 1)/(1-y) :=
    eventually_nhdsWithin_iff.mp ((subcritical_slope_limit hc).eventually (Ioi_mem_nhds hb))
  have hP : ContinuousAt (fun p : ℝ × ℝ => p.1) ((1 : ℝ),0) := continuous_fst.continuousAt
  have hC : ContinuousAt (fun p : ℝ × ℝ => c*p.1) ((1 : ℝ),0) := by fun_prop
  have hAbs : ContinuousAt (fun p : ℝ × ℝ => |p.2|-p.1) ((1 : ℝ),0) := by fun_prop
  have hSmall : ContinuousAt (fun p : ℝ × ℝ => p.2 * L p) ((1 : ℝ),0) :=
    continuous_snd.continuousAt.mul hCont
  have hAt : a-b < (fun p : ℝ × ℝ => p.2*L p) ((1 : ℝ),0) := by simpa using sub_neg.mpr hab
  have hRadialAt := hP.tendsto.eventually hRadial
  filter_upwards [hDiff.eventually (Ioi_mem_nhds (sub_pos.mpr hD)),
    hP.eventually (Ioi_mem_nhds zero_lt_one), hC.eventually (Iio_mem_nhds (show c*1 < 1 by simpa using hc.2)),
    hAbs.eventually (Iio_mem_nhds (show |(0:ℝ)|-(1:ℝ)<0 by norm_num)),
    hSmall.eventually (Ioi_mem_nhds hAt),hRadialAt]
      with p hGapP hM hCM hGP hSmallP hRadialP hg hv d hd
  have hM1 : p.1 < 1 := by linarith
  have hR : b * (1-p.1) < diagonalCurvature c p.1-diagonalCurvature c 1 :=
    (lt_div_iff₀ (sub_pos.mpr hM1)).1 (hRadialP hM1.ne)
  have hGrad := mul_le_mul_of_nonneg_left (show p.2 ≤ 1-p.1 by linarith) hb0
  have hComp := mul_lt_mul_of_pos_right hSmallP hg
  have hAnchor := anchor_hessian_lower_by_schur (c := c) (g := p.2) hM hCM
    (sub_neg.mp hGP) (sub_pos.mp hGapP) hd
  change diagonalCurvature c p.1+p.2^2*L p ≤ _ at hAnchor
  nlinarith only [hR,hGrad,hComp,hAnchor]


noncomputable def antiDirection : ℝ × ℝ := (Real.sqrt 2/2,-(Real.sqrt 2/2))

private theorem antiDirection_unit : euclideanSquare antiDirection = 1 := by
  have hk := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  norm_num [euclideanSquare,antiDirection]
  nlinarith only [hk]

private theorem antiDirection_sum : antiDirection.1+antiDirection.2=0 := by simp [antiDirection]

theorem anchor_trial_exact {c m g : ℝ} (hm : 0 < m) (hcm : c*m < 1) (hmg : |g| < m) :
    lineHessian (normalizeCost 1 0 0 c) (m-g,m+g) antiDirection =
      diagonalCurvature c m+g^2*gapCoefficient c m g := by
  let k := Real.sqrt 2/2
  have hk : k^2=1/2 := by dsimp [k]; nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  have hSquare : (g/m)^2 < 1 := by
    rw [← sq_abs (g/m), ← one_pow (n := 2)]
    apply (sq_lt_sq₀ (abs_nonneg _) zero_le_one).mpr
    rwa [abs_div,abs_of_pos hm,div_lt_one hm]
  have h := normalized_anchor_hessian_formula c m g 0 (-k) hm hmg hcm
  simp only [zero_sub,zero_add,hessianQuadraticNumerator,zero_pow
    (by decide : (2:ℕ) ≠ 0),zero_mul,mul_zero,zero_add,neg_neg,neg_sq,hk] at h
  change lineHessian (normalizeCost 1 0 0 c) (m-g,m+g) (k,-k) = _
  rw [h, ← gap_decomposition hm hcm hSquare]
  unfold gapDiagonal D
  rw [show ∀ x : ℝ, 1/2*x = x/2 from fun x => by ring, div_div]

private noncomputable def P (r : ℝ) := 8-7*r+6*r^2
noncomputable def U (r : ℝ) := (1-r)*r^5

noncomputable def radialCoefficient (c r y : ℝ) : ℝ :=
  let h := c*y-r
  c^7 * (6*U r-P r*(10*r^3-15*r^4) +
    P r*h*((20*r^3-10*r^2)+(15*r^2-5*r)*h+(6*r-1)*h^2+h^3)) / (2*U r*U (c*y))

private theorem q_chart {c m : ℝ} (hc : 0 < c) (hm : 0 < m) (hx : c*m < 1) :
    diagonalCurvature c m = c^5 * P (c*m)/(2*U (c*m)) := by
  unfold diagonalCurvature P U
  field_simp [hc.ne',hm.ne',(sub_pos.mpr hx).ne']

private theorem radial_numerator_split (r h : ℝ) :
    P (r+h)*U r - P r*U (r+h) =
      -r^4*anchorRadialNumerator r*h +
        (6*U r-P r*(10*r^3-15*r^4))*h^2 +
        P r*h^3*((20*r^3-10*r^2)+(15*r^2-5*r)*h+(6*r-1)*h^2+h^3) := by
  unfold P U anchorRadialNumerator
  ring

theorem critical_radial_decomposition {c m y : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hy : 0 < y) (hx : c*m < 1) (hx' : c*y < 1) (hRoot : anchorRadialNumerator (c*m)=0) :
    diagonalCurvature c y - diagonalCurvature c m =
      (y-m)^2*radialCoefficient c (c*m) y := by
  have hUm : U (c*m) ≠ 0 := by unfold U; positivity
  have hUy : U (c*y) ≠ 0 := by unfold U; positivity
  have hScale : c*m+(c*y-c*m)=c*y := by ring
  have h := radial_numerator_split (c*m) (c*y-c*m)
  rw [hScale,hRoot] at h
  rw [q_chart hc hy hx',q_chart hc hm hx]
  unfold radialCoefficient
  dsimp only
  field_simp [hUm,hUy]
  linear_combination h

theorem critical_radial_quadratic_coefficient {c m : ℝ} (hc : 0 < c) (hm : 0 < m)
    (hx : c*m < 1) (hRoot : anchorRadialNumerator (c*m)=0) :
    let R := c*(76-106*(c*m)+72*(c*m)^2)/(4*(1-c*m)^2*m^6)
    0 < R ∧ Tendsto (radialCoefficient c (c*m)) (𝓝 m) (𝓝 R) := by
  let x := c*m
  have hU : 0 < U x := by unfold U; dsimp [x]; positivity
  have hPoly : 0 < 76-106*x+72*x^2 := by nlinarith only [sq_nonneg (x-53/72)]
  let R := c*(76-106*x+72*x^2)/(4*(1-x)^2*m^6)
  have hR : 0 < R := by unfold R; positivity
  have hCont : ContinuousAt (radialCoefficient c x) m := by
    unfold radialCoefficient U P
    dsimp only
    fun_prop (disch := first | positivity | norm_num [x, hm.ne', hc.ne', (sub_pos.mpr hx).ne'])
  have hReduction : 6*U x-P x*(10*x^3-15*x^4) = x^4*(76-106*x+72*x^2)/2 := by
    change anchorRadialNumerator x = 0 at hRoot
    unfold P U anchorRadialNumerator at *
    linear_combination -2*x^3*hRoot
  have hAt : radialCoefficient c x m = R := by
    unfold radialCoefficient R
    change _ / (2*U x*U x) = _
    simp only [show c*m-x=0 by simp [x],zero_mul,add_zero]
    rw [hReduction]
    dsimp only [U,x]
    field_simp [hc.ne',hm.ne',(sub_pos.mpr hx).ne']
    ring
  refine ⟨hR, ?_⟩
  change Tendsto (radialCoefficient c x) (𝓝 m) (𝓝 R)
  rw [← hAt]
  exact hCont.tendsto

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.FixedCapWeakGap
