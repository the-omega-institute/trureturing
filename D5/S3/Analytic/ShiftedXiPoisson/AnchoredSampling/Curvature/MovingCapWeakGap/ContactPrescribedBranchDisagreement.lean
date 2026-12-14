/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactPrescribedBranchDisagreement
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactPrescribedBranchDisagreement
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Prescribed Hessian thresholds separate the two inverse angular gates on a set of positive volume. -/
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreement
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Analytic.Linear

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactPrescribedBranchDisagreement

noncomputable section

private theorem reflected_level {B C L : ℝ} (hC : C ≠ 0) (hL : L^2 < B^2+C^2) :
    ∃ x y : ℝ, x^2+y^2 = 1 ∧ 0 < y ∧
      min (B*x+C*y) (B*x-C*y) < L ∧ L < max (B*x+C*y) (B*x-C*y) := by
  let S := B^2+C^2
  have hS : 0 < S := add_pos_of_nonneg_of_pos (sq_nonneg B) (sq_pos_of_ne_zero hC)
  have hLs : L^2 < S := hL
  let x := L*B/S
  have hx : x^2 < 1 := by
    unfold x
    rw [div_pow, div_lt_iff₀ (sq_pos_of_pos hS), one_mul]
    calc
      (L*B)^2 = L^2*B^2 := by ring
      _ ≤ L^2*S := mul_le_mul_of_nonneg_left (by dsimp [S]; linarith [sq_nonneg C]) (sq_nonneg _)
      _ < S^2 := by rw [pow_two S]; exact mul_lt_mul_of_pos_right hLs hS
  let y := Real.sqrt (1-x^2)
  have hy : 0 < y := Real.sqrt_pos.2 (sub_pos.mpr hx)
  have hy2 : y^2 = 1-x^2 := Real.sq_sqrt (sub_nonneg.mpr hx.le)
  have hDelta : |L-B*x| < |C| * y := by
    have hRight : 0 < |C| * y := mul_pos (abs_pos.mpr hC) hy
    apply lt_of_pow_lt_pow_left₀ 2 hRight.le
    rw [sq_abs, mul_pow, sq_abs, hy2]
    have hDiff : C^2*(1-x^2) - (L-B*x)^2 = C^2*(1-L^2/S) := by
      unfold x S
      field_simp [show B^2+C^2 ≠ 0 from hS.ne']
      ring
    have hPos : 0 < C^2*(1-L^2/S) :=
      mul_pos (sq_pos_of_ne_zero hC) (sub_pos.mpr ((div_lt_one hS).2 hLs))
    linarith only [hDiff,hPos]
  refine ⟨x,y,by linarith only [hy2],hy,?_⟩
  rcases lt_or_gt_of_ne hC with hNeg | hPos
  · rw [abs_of_neg hNeg] at hDelta
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hDelta
    have hm : B*x+C*y ≤ B*x-C*y := by linarith [mul_neg_of_neg_of_pos hNeg hy]
    rw [min_eq_left hm,max_eq_right hm]
    constructor <;> linarith
  · rw [abs_of_pos hPos] at hDelta
    obtain ⟨h₁,h₂⟩ := abs_lt.mp hDelta
    have hm : B*x-C*y ≤ B*x+C*y := by linarith [mul_pos hPos hy]
    rw [min_eq_right hm,max_eq_left hm]
    constructor <;> linarith

private theorem reflected_angular_level {B C L t : ℝ} (ht : 0 < t)
    (hC : C ≠ 0) (hL : L^2 < B^2+C^2) :
    let F (θ : ℝ) := B * Real.cos (2*θ) + C * Real.sin (2*θ)
    ∃ b : ℝ, |t*b| < 1 ∧
      min (F (Real.arcsin (t*b))) (F (Real.pi - Real.arcsin (t*b))) < L ∧
      L < max (F (Real.arcsin (t*b))) (F (Real.pi - Real.arcsin (t*b))) := by
  intro F
  obtain ⟨x,y,hUnit,hy,hLow,hHigh⟩ := reflected_level hC hL
  have hx : x^2 < 1 := by nlinarith [sq_pos_of_pos hy]
  have hxRange : -1 < x ∧ x < 1 := by
    have hxAbs : |x| < 1 := by
      apply lt_of_pow_lt_pow_left₀ 2 zero_le_one
      simpa using hx
    exact abs_lt.mp hxAbs
  let θ := Real.arccos x / 2
  have hθ : 0 < θ := half_pos (Real.arccos_pos.mpr hxRange.2)
  have hθ' : θ < Real.pi/2 := by
    dsimp only [θ]
    exact div_lt_div_of_pos_right (Real.arccos_lt_pi.mpr hxRange.1) (by norm_num)
  have ha : 2*θ = Real.arccos x := by dsimp [θ]; ring
  have hc : Real.cos (2*θ) = x := by rw [ha,Real.cos_arccos hxRange.1.le hxRange.2.le]
  have hs : Real.sin (2*θ) = y := by
    rw [ha, Real.sin_arccos, show 1-x^2 = y^2 by linarith, Real.sqrt_sq hy.le]
  have hsθ : |Real.sin θ| < 1 := by
    have hNonneg : 0 ≤ Real.sin θ := Real.sin_nonneg_of_nonneg_of_le_pi hθ.le (by linarith [Real.pi_pos])
    rw [abs_of_nonneg hNonneg]
    calc
      Real.sin θ < Real.sin (Real.pi/2) :=
        Real.strictMonoOn_sin
          ⟨by linarith [Real.pi_pos],hθ'.le⟩
          ⟨by linarith [Real.pi_pos],le_rfl⟩ hθ'
      _ = 1 := Real.sin_pi_div_two
  let b := Real.sin θ/t
  have hb : t*b = Real.sin θ := by dsimp [b]; field_simp
  have hArcsin : Real.arcsin (t*b) = θ := by
    rw [hb,Real.arcsin_sin (by linarith [Real.pi_pos]) hθ'.le]
  have hF₁ : F θ = B*x+C*y := by simp only [F,hc,hs]
  have hF₂ : F (Real.pi-θ) = B*x-C*y := by
    have hAng : 2*(Real.pi-θ) = -(2*θ)+2*Real.pi := by ring
    simp only [F,hAng,Real.cos_add_two_pi,Real.sin_add_two_pi,Real.cos_neg,Real.sin_neg,hc,hs]
    ring
  refine ⟨b, hb ▸ ?_, ?_⟩
  · exact hsθ
  · rw [hArcsin,hF₁,hF₂]
    exact ⟨hLow,hHigh⟩

private theorem rotated_quadratic (m g b u v θ : ℝ)
    (hUnit : u^2+v^2=1) :
    let Q (x y : ℝ) := m*x^2+2*b*x*y+g*y^2
    let A := (m+g)/2
    let B := (m-g)/2*(u^2-v^2)+2*b*u*v
    let C := (g-m)*u*v+b*(u^2-v^2)
    Q (u*Real.cos θ-v*Real.sin θ) (v*Real.cos θ+u*Real.sin θ) =
      A+B*Real.cos (2*θ)+C*Real.sin (2*θ) := by
  intro Q A B C
  rw [Real.cos_two_mul, Real.sin_two_mul]
  dsimp only [Q,A,B,C]
  have hS := Real.sin_sq_add_cos_sq θ
  linear_combination (m+g)/2 * (Real.cos θ^2 + Real.sin θ^2) * hUnit +
    ((m+g)/2 - ((m-g)/2*(u^2-v^2)+2*b*u*v)) * hS

private theorem rotated_radius_invariant (P b u v : ℝ) (hUnit : u^2+v^2=1) :
    (P*(u^2-v^2)+2*b*u*v)^2 + (-2*P*u*v+b*(u^2-v^2))^2 = P^2+b^2 := by
  linear_combination (P^2+b^2)*(u^2+v^2+1)*hUnit

private theorem quadratic_deviation_bound (m g b x y : ℝ) (hUnit : x^2+y^2=1) :
    (m*x^2+2*b*x*y+g*y^2-(m+g)/2)^2 ≤ ((m-g)/2)^2+b^2 := by
  let P := (m-g)/2
  have hExpr : m*x^2+2*b*x*y+g*y^2-(m+g)/2 = P*(x^2-y^2)+2*b*x*y := by
    dsimp [P]
    linear_combination (m+g)/2*hUnit
  rw [hExpr]
  change (P*(x^2-y^2)+2*b*x*y)^2 ≤ P^2+b^2
  linarith only [rotated_radius_invariant P b x y hUnit,
    sq_nonneg (-2*P*x*y+b*(x^2-y^2))]

private theorem between_values_inside_spectral_range (m g b L x y x' y' : ℝ)
    (hLowNorm : x^2+y^2=1) (hHighNorm : x'^2+y'^2=1)
    (hLow : m*x^2+2*b*x*y+g*y^2 < L)
    (hHigh : L < m*x'^2+2*b*x'*y'+g*y'^2) :
    (L-(m+g)/2)^2 < ((m-g)/2)^2+b^2 := by
  let A := (m+g)/2
  by_cases h : A ≤ L
  · have h₁ : (L-A)^2 < (m*x'^2+2*b*x'*y'+g*y'^2-A)^2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
    exact h₁.trans_le (quadratic_deviation_bound m g b x' y' hHighNorm)
  · have h₁ : (A-L)^2 < (A-(m*x^2+2*b*x*y+g*y^2))^2 :=
      pow_lt_pow_left₀ (by linarith) (by linarith) (by norm_num)
    have h₂ : (L-A)^2 < (m*x^2+2*b*x*y+g*y^2-A)^2 := by nlinarith only [h₁]
    exact h₂.trans_le (quadratic_deviation_bound m g b x y hLowNorm)

open Set
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open WeightedCappedLimit SignedDirectionGain
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactSublevelVolume
open private direction_basis_image from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.GlobalDirectionGain
open private coordinateMixed from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.SignedDirectionGain
open private angle_in_basis from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactBranchDisagreement

private theorem actual_crossing_at_prescribed_level {c t L θ₀ : ℝ}
    {x d dLow dHigh : ℝ × ℝ} (ht : 0 < t) (hCap : c ∈ Icc 0 1)
    (hx : x ∈ depthTriangle 1)
    (hd : euclideanSquare d = 1)
    (hdLow : euclideanSquare dLow = 1) (hdHigh : euclideanSquare dHigh = 1) :
    let H := lineHessian (normalizeCost 1 0 (t^5) c) x
    H dLow < L → L < H dHigh →
    H (angleDirection d θ₀) ≠ H (angleDirection d (Real.pi-θ₀)) →
    ∃ b : ℝ, |t*b| < 1 ∧
      min (H (angleDirection d (Real.arcsin (t*b))))
          (H (angleDirection d (Real.pi-Real.arcsin (t*b)))) < L ∧
      L < max (H (angleDirection d (Real.arcsin (t*b))))
          (H (angleDirection d (Real.pi-Real.arcsin (t*b)))) := by
  intro H hLow hHigh hWitness
  let basis (z : ℝ × ℝ) := z.1 • meanDirection + z.2 • gapDirection
  have hImage (direction : ℝ × ℝ) (h : euclideanSquare direction = 1) :
      direction ∈ basis '' {z | euclideanSquare z = 1} :=
    direction_basis_image.symm ▸ h
  obtain ⟨⟨u,v⟩,huv,rfl⟩ := hImage d hd
  obtain ⟨⟨u₁,v₁⟩,h₁,rfl⟩ := hImage dLow hdLow
  obtain ⟨⟨u₂,v₂⟩,h₂,rfl⟩ := hImage dHigh hdHigh
  change u^2+v^2=1 at huv
  change u₁^2+v₁^2=1 at h₁
  change u₂^2+v₂^2=1 at h₂
  let m := H meanDirection
  let g := H gapDirection
  let b := coordinateMixed (normalizeCost 1 0 (t^5) c) x
  let A := (m+g)/2
  let B := (m-g)/2*(u^2-v^2)+2*b*u*v
  let C := (g-m)*u*v+b*(u^2-v^2)
  have hForm (a b' : ℝ) : H (a • meanDirection + b' • gapDirection) =
      m*a^2+2*b*a*b'+g*b'^2 :=
    recovery_basis_quadratic hCap hx a b'
  change H (u₁ • meanDirection+v₁ • gapDirection) < L at hLow
  change L < H (u₂ • meanDirection+v₂ • gapDirection) at hHigh
  rw [hForm] at hLow hHigh
  have hL := between_values_inside_spectral_range m g b L u₁ v₁ u₂ v₂ h₁ h₂ hLow hHigh
  have hRadius : B^2+C^2 = ((m-g)/2)^2+b^2 := by
    unfold B C
    rw [show (g-m)*u*v = -2*((m-g)/2)*u*v by ring]
    exact rotated_radius_invariant ((m-g)/2) b u v huv
  have hEq (θ : ℝ) : H (angleDirection (basis (u,v)) θ) =
      A + (B*Real.cos (2*θ)+C*Real.sin (2*θ)) := by
    dsimp only [basis]
    rw [angle_in_basis,hForm]
    have hRot := rotated_quadratic m g b u v θ huv
    dsimp only at hRot
    exact hRot.trans (by dsimp only [A,B,C]; ring)
  have hC : C ≠ 0 := by
    intro hZero
    apply hWitness
    rw [hEq,hEq,hZero]
    have hθ : 2*(Real.pi-θ₀) = -(2*θ₀)+2*Real.pi := by ring
    simp only [hθ,Real.cos_add_two_pi,Real.cos_neg,zero_mul,add_zero]
  obtain ⟨b',hb',hMin,hMax⟩ := reflected_angular_level ht hC (show (L-A)^2 < B^2+C^2 by
    rw [hRadius]
    exact hL)
  refine ⟨b',hb',?_⟩
  rw [hEq,hEq]
  constructor
  · rw [← add_min]
    linarith
  · rw [← add_max]
    linarith

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit
open private rationalDomain isOpen_rationalDomain normalizeCost_slice_smoothOn from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.WeightedCappedLimit

private theorem rational_cost_analytic (α β γ c : ℝ) :
    AnalyticOnNhd ℝ (normalizeCost α β γ c) ((fun z : ℝ × ℝ => (c,z)) ⁻¹' rationalDomain) := by
  intro z hz
  have hp : (c,z) ∈ rationalDomain := hz
  obtain ⟨hu, huv, hl, ho, hr⟩ : 0 < z.1 ∧ z.1 < z.2 ∧ 0 < 2-c*z.1 ∧
      0 < 2-c*z.2 ∧ 0 < 2-c*z.1-c*z.2 := hp
  have hv := hu.trans huv
  have hGap := sub_pos.mpr huv
  unfold normalizeCost
  dsimp only
  have hf : AnalyticAt ℝ (fun x : ℝ × ℝ => x.1) z := analyticAt_fst
  have hs : AnalyticAt ℝ (fun x : ℝ × ℝ => x.2) z := analyticAt_snd
  fun_prop (disch := positivity)

private theorem directional_hessian_analytic (α β γ c : ℝ) (d : ℝ × ℝ) :
    AnalyticOnNhd ℝ (fun z => lineHessian (normalizeCost α β γ c) z d)
      ((fun z : ℝ × ℝ => (c,z)) ⁻¹' rationalDomain) := by
  let U := (fun z : ℝ × ℝ => (c,z)) ⁻¹' rationalDomain
  let F := normalizeCost α β γ c
  let D := iteratedFDeriv ℝ 2 F
  have hOpen : IsOpen U := isOpen_rationalDomain.preimage (by fun_prop)
  have hDer : AnalyticOnNhd ℝ D U := (rational_cost_analytic α β γ c).iteratedFDeriv 2
  have hLine : AnalyticOnNhd ℝ (fun z => D z (fun _ => d)) U :=
    (ContinuousMultilinearMap.apply ℝ (fun _ : Fin 2 => ℝ × ℝ) ℝ (fun _ => d)).comp_analyticOnNhd hDer
  apply AnalyticOnNhd.congr hOpen hLine
  intro z hz
  exact (line_second_eq_second_frechet hOpen (normalizeCost_slice_smoothOn α β γ c) hz d).symm

private theorem rational_slice_convex (c : ℝ) :
    Convex ℝ ((fun z : ℝ × ℝ => (c,z)) ⁻¹' rationalDomain) := by
  intro x hx y hy a b ha hb hab
  obtain ⟨hx1,hx2,hx3,hx4,hx5⟩ :
    0 < x.1 ∧ x.1 < x.2 ∧ 0 < 2-c*x.1 ∧ 0 < 2-c*x.2 ∧ 0 < 2-c*x.1-c*x.2 := hx
  obtain ⟨hy1,hy2,hy3,hy4,hy5⟩ :
    0 < y.1 ∧ y.1 < y.2 ∧ 0 < 2-c*y.1 ∧ 0 < 2-c*y.2 ∧ 0 < 2-c*y.1-c*y.2 := hy
  have hWeighted {u v : ℝ} (hu : 0 < u) (hv : 0 < v) : 0 < a*u+b*v := by
    by_cases hap : 0 < a
    · exact add_pos_of_pos_of_nonneg (mul_pos hap hu) (mul_nonneg hb hv.le)
    · exact add_pos_of_nonneg_of_pos (mul_nonneg ha hu.le) (mul_pos (by linarith) hv)
  change 0 < a*x.1+b*y.1 ∧ a*x.1+b*y.1 < a*x.2+b*y.2 ∧
    0 < 2-c*(a*x.1+b*y.1) ∧ 0 < 2-c*(a*x.2+b*y.2) ∧
    0 < 2-c*(a*x.1+b*y.1)-c*(a*x.2+b*y.2)
  refine ⟨hWeighted hx1 hy1,?_,?_,?_,?_⟩
  · nlinarith only [hWeighted (sub_pos.mpr hx2) (sub_pos.mpr hy2)]
  · nlinarith only [hWeighted hx3 hy3,hab]
  · nlinarith only [hWeighted hx4 hy4,hab]
  · nlinarith only [hWeighted hx5 hy5,hab]

private theorem actual_contrast_nonvanishing (α β γ c : ℝ) (d d' : ℝ × ℝ) :
    let U := (fun z : ℝ × ℝ => (c,z)) ⁻¹' rationalDomain
    let F (z : ℝ × ℝ) := lineHessian (normalizeCost α β γ c) z d -
      lineHessian (normalizeCost α β γ c) z d'
    (∃ x ∈ U, F x ≠ 0) →
    ∀ V ⊆ U, IsOpen V → V.Nonempty → ∃ y ∈ V, F y ≠ 0 := by
  intro U F hWitness V hVU hOpen hNonempty
  obtain ⟨x,hx,hxne⟩ := hWitness
  obtain ⟨y,hy⟩ := hNonempty
  by_contra! hZero
  have hAn : AnalyticOnNhd ℝ F U :=
    (directional_hessian_analytic α β γ c d).sub
      (directional_hessian_analytic α β γ c d')
  have hEv : F =ᶠ[𝓝 y] (fun _ => (0 : ℝ)) := by
    filter_upwards [hOpen.mem_nhds hy] with z hz
    exact hZero z hz
  exact hxne (hAn.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const
    (rational_slice_convex c).isPreconnected (hVU hy) hEv hx)

open Set Filter Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open WeightedCappedLimit

private def interiorDepth : Set (ℝ × ℝ) :=
  {x | 0 < x.1 ∧ x.1 < x.2 ∧ x.2 < 1}

private theorem interior_depth_open : IsOpen interiorDepth :=
  (isOpen_lt continuous_const continuous_fst).inter
    ((isOpen_lt continuous_fst continuous_snd).inter (isOpen_lt continuous_snd continuous_const))

private theorem interior_depth_closure {x : ℝ × ℝ} (hx : x ∈ depthTriangle 1) :
    x ∈ closure interiorDepth := by
  have hcont : ContinuousAt (fun r : ℝ => r • x) 1 := by fun_prop
  have hlim : Tendsto (fun r : ℝ => r • x) (𝓝[<] 1) (𝓝 x) := by
    simpa only [one_smul] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  apply mem_closure_of_tendsto hlim
  have hPositive : ∀ᶠ r in 𝓝[<] (1 : ℝ), 0 < r :=
    mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds zero_lt_one)
  have hSmall : ∀ᶠ r in 𝓝[<] (1 : ℝ), r < 1 := self_mem_nhdsWithin
  filter_upwards [hPositive,hSmall] with r hr hr₁
  change 0 < r*x.1 ∧ r*x.1 < r*x.2 ∧ r*x.2 < 1
  exact ⟨mul_pos hr hx.1,mul_lt_mul_of_pos_left hx.2.1 hr,
    (mul_le_of_le_one_right hr.le hx.2.2).trans_lt hr₁⟩

private theorem open_spectral_band {c t L : ℝ} {x dLow dHigh : ℝ × ℝ}
    (hCap : c ∈ Icc 0 1) (hx : x ∈ depthTriangle 1) :
    let H (z d : ℝ × ℝ) := lineHessian (normalizeCost 1 0 (t^5) c) z d
    H x dLow < L → L < H x dHigh →
    ∃ V : Set (ℝ × ℝ), IsOpen V ∧ V.Nonempty ∧
      ∀ z ∈ V, z ∈ depthTriangle 1 ∧ z.2 < 1 ∧ H z dLow < L ∧ L < H z dHigh := by
  intro H hlo hhi
  have hCont (d : ℝ × ℝ) : ContinuousAt (fun z => H z d) x := by
    have h := normalizedHessian_continuousAt (α := 1) (β := 0) (γ := t^5)
      (d := d) (mem_rationalDomain hCap hx)
    exact h.comp (x := x) (show ContinuousAt (fun z : ℝ × ℝ => (c,z,d)) x by fun_prop)
  have hBand : {z | H z dLow < L ∧ L < H z dHigh} ∈ 𝓝 x :=
    (hCont dLow).eventually (Iio_mem_nhds hlo) |>.and ((hCont dHigh).eventually (Ioi_mem_nhds hhi))
  obtain ⟨U,hU,ho,hxU⟩ := mem_nhds_iff.mp hBand
  refine ⟨U ∩ interiorDepth,ho.inter interior_depth_open,?_,?_⟩
  · exact mem_closure_iff_nhds.mp (interior_depth_closure hx) U (ho.mem_nhds hxU)
  · intro z hz
    have hInside : 0 < z.1 ∧ z.1 < z.2 ∧ z.2 < 1 := hz.2
    obtain ⟨hl,hh⟩ := hU hz.1
    exact ⟨⟨hInside.1,hInside.2.1,hInside.2.2.le⟩,hInside.2.2,hl,hh⟩

open Set Filter Topology MeasureTheory
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSamplingWeightedTransition
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature
open WeightedCappedLimit QuarticDepthInfima
open MovingCapWeakGap.ContactCurve MovingCapWeakGap.ContactSublevelVolume
open MovingCapWeakGap.ContactSignedDensity
open private restoredDepth from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactSignedDensity

private theorem prescribed_gate_positive_volume {rho t W L b₀ : ℝ} {d x : ℝ × ℝ}
    (ht : 0 < t) (hCap : capAt rho (t,W) ∈ Icc 0 1)
    (hx : x ∈ depthTriangle 1) (hxBound : x.2 < 1) (hb : |t*b₀| < 1) :
    let H := contactHessian rho (t,W)
    let a (b : ℝ) := Real.arcsin (t*b)
    let c (b : ℝ) := Real.pi-a b
    let va := H (x,angleDirection d (a b₀))
    let vc := H (x,angleDirection d (c b₀))
    min va vc < L → L < max va vc →
    let gate := contactSamples H d L
    let plus := branchGate t a gate
    let minus := branchGate t c gate
    0 < (volume : Measure ((ℝ × ℝ) × ℝ)) ((plus \ minus) ∪ (minus \ plus)) := by
  intro H a c va vc hLo hHi gate plus minus
  let z₀ : (ℝ × ℝ) × ℝ := (scaledDepth t x,b₀)
  let restore (z : (ℝ × ℝ) × ℝ) := depths (t,z.1)
  let P (f : ℝ → ℝ) (z : (ℝ × ℝ) × ℝ) := H (restore z,angleDirection d (f z.2))
  have hRestore0 : restore z₀ = x := scaledDepth_inverse ht.ne' x
  have ha : Continuous a := by unfold a; fun_prop
  have hc : Continuous c := by unfold c; fun_prop
  have hRestore : Continuous restore := by unfold restore depths; fun_prop
  have hC (f : ℝ → ℝ) (hf : Continuous f) : ContinuousAt (P f) z₀ := by
    let embed (z : (ℝ × ℝ) × ℝ) := (capAt rho (t,W),restore z,angleDirection d (f z.2))
    have hMap : Continuous embed := by dsimp [embed,angleDirection]; fun_prop
    have hX : restore z₀ ∈ depthTriangle 1 := by rwa [hRestore0]
    have hH := normalizedHessian_continuousAt (α := 1) (β := 0) (γ := t^5)
      (d := angleDirection d (f z₀.2)) (mem_rationalDomain hCap hX)
    exact hH.comp (x := z₀) hMap.continuousAt
  have hFeas : ∀ᶠ z in 𝓝 z₀, restore z ∈ depthTriangle 1 := by
    have hLow : ∀ᶠ z in 𝓝 z₀, 0 < (restore z).1 :=
      hRestore.continuousAt.fst.eventually (Ioi_mem_nhds (show 0 < (restore z₀).1 by rw [hRestore0]; exact hx.1))
    have hOrder : ∀ᶠ z in 𝓝 z₀, (restore z).1 < (restore z).2 :=
      hRestore.continuousAt.fst.eventually_lt hRestore.continuousAt.snd
        (by rw [hRestore0]; exact hx.2.1)
    have hHigh : ∀ᶠ z in 𝓝 z₀, (restore z).2 < 1 :=
      hRestore.continuousAt.snd.eventually (Iio_mem_nhds (show (restore z₀).2 < 1 by rw [hRestore0]; exact hxBound))
    filter_upwards [hLow,hOrder,hHigh] with z hl ho hh
    exact ⟨hl,ho,hh.le⟩
  have hRange : ∀ᶠ z in 𝓝 z₀, |t*z.2| < 1 := by
    have hContinuous : Continuous (fun z : (ℝ × ℝ) × ℝ => |t*z.2|) := by fun_prop
    exact hContinuous.continuousAt.eventually (Iio_mem_nhds hb)
  have hMem (f : ℝ → ℝ) (z : (ℝ × ℝ) × ℝ) :
      z ∈ branchGate t f gate ↔ |t*z.2| < 1 ∧ restore z ∈ depthTriangle 1 ∧ P f z < L := by
    have hDepth : ((1-t*(z.1.2+z.1.1),1-t*(z.1.2-z.1.1)) : ℝ × ℝ) = restore z := by
      apply Prod.ext <;> dsimp [restore,depths] <;> ring
    simp [branchGate,restoredDepth,gate,contactSamples,hDepth,P]
  have hEval (f : ℝ → ℝ) : P f z₀ = H (x,angleDirection d (f b₀)) := by
    have hz : z₀.2 = b₀ := rfl
    change H (restore z₀,angleDirection d (f z₀.2)) = _
    rw [hRestore0,hz]
  apply Measure.measure_pos_of_mem_nhds volume (x := z₀)
  rcases le_total va vc with hOrder | hOrder
  · rw [min_eq_left hOrder] at hLo
    rw [max_eq_right hOrder] at hHi
    have hBelow := (hC a ha).eventually (Iio_mem_nhds (show P a z₀ < L by rwa [hEval]))
    have hAbove := (hC c hc).eventually (Ioi_mem_nhds (show L < P c z₀ by rwa [hEval]))
    filter_upwards [hFeas,hRange,hBelow,hAbove] with z hf hr hz hz'
    exact Or.inl ⟨(hMem a z).2 ⟨hr,hf,hz⟩, fun hm => (not_lt_of_ge hz'.le) ((hMem c z).1 hm).2.2⟩
  · rw [min_eq_right hOrder] at hLo
    rw [max_eq_left hOrder] at hHi
    have hBelow := (hC c hc).eventually (Iio_mem_nhds (show P c z₀ < L by rwa [hEval]))
    have hAbove := (hC a ha).eventually (Ioi_mem_nhds (show L < P a z₀ by rwa [hEval]))
    filter_upwards [hFeas,hRange,hBelow,hAbove] with z hf hr hz hz'
    exact Or.inr ⟨(hMem c z).2 ⟨hr,hf,hz⟩, fun hm => (not_lt_of_ge hz'.le) ((hMem a z).1 hm).2.2⟩

private theorem prescribed_positive_volume_of_bracket {rho t W L θ : ℝ}
    {x x₀ d dLow dHigh : ℝ × ℝ}
    (ht : 0 < t) (hCap : capAt rho (t,W) ∈ Icc 0 1)
    (hx : x ∈ depthTriangle 1) (hx₀ : x₀ ∈ depthTriangle 1)
    (hd : euclideanSquare d = 1)
    (hLowUnit : euclideanSquare dLow = 1) (hHighUnit : euclideanSquare dHigh = 1) :
    let H := contactHessian rho (t,W)
    H (x,dLow) < L → L < H (x,dHigh) →
    H (x₀,angleDirection d θ) ≠ H (x₀,angleDirection d (Real.pi-θ)) →
    let gate := contactSamples H d L
    let plus := branchGate t (fun b => Real.arcsin (t*b)) gate
    let minus := branchGate t (fun b => Real.pi-Real.arcsin (t*b)) gate
    0 < (volume : Measure ((ℝ × ℝ) × ℝ)) ((plus \ minus) ∪ (minus \ plus)) := by
  intro H hLo hHi hWitness gate plus minus
  obtain ⟨V,hOpen,hNonempty,hBand⟩ := open_spectral_band hCap hx hLo hHi
  let a := angleDirection d θ
  let b := angleDirection d (Real.pi-θ)
  have hF := actual_contrast_nonvanishing 1 0 (t^5) (capAt rho (t,W)) a b
  have hSome : ∃ z ∈ V, H (z,a) ≠ H (z,b) := by
    obtain ⟨z,hz,hne⟩ := hF
      ⟨x₀,mem_rationalDomain hCap hx₀,sub_ne_zero.mpr hWitness⟩ V
      (fun y hy => mem_rationalDomain hCap (hBand y hy).1) hOpen hNonempty
    exact ⟨z,hz,sub_ne_zero.mp hne⟩
  obtain ⟨z,hz,hDiff⟩ := hSome
  obtain ⟨hzDepth,hzInterior,hzLow,hzHigh⟩ := hBand z hz
  obtain ⟨b₀,hb₀,hLo',hHi'⟩ :=
    actual_crossing_at_prescribed_level ht hCap hzDepth hd hLowUnit hHighUnit hzLow hzHigh hDiff
  exact prescribed_gate_positive_volume ht hCap hzDepth hzInterior hb₀ hLo' hHi'

open FixedCapAnchorRadial FixedCapWeakGap

open MovingCapWeakGap.ContactProfile MovingCapWeakGap.ContactJointDirection
open MovingCapWeakGap.ContactBranchDisagreement
open JointDirectionReduction

private theorem midpoint_supplies_contrast {rho : ℝ}
    (hRoot : anchorRadialNumerator rho = 0) :
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ d : ℝ × ℝ, euclideanSquare d = 1 →
      ∃ x ∈ depthTriangle 1, ∃ θ : ℝ,
        contactHessian rho (t,k) (x,angleDirection d θ) ≠
          contactHessian rho (t,k) (x,angleDirection d (Real.pi-θ)) := by
  intro k
  filter_upwards [moving_cap_contact_branches_disagree hRoot (h := 1) zero_lt_one] with t hMid
  intro d hd
  obtain ⟨q,_,_,hVolume⟩ := hMid d hd
  obtain ⟨z,hMem⟩ := MeasureTheory.nonempty_of_measure_ne_zero (ne_of_gt hVolume)
  let x := restoredDepth t z.1
  let θ := Real.arcsin (t*z.2)
  rcases hMem with ⟨hYes,hNo⟩ | ⟨hYes,hNo⟩
  · refine ⟨x,hYes.2.1,θ,?_⟩
    intro hEq
    exact hNo ⟨hYes.1,hYes.2.1,hEq ▸ hYes.2.2⟩
  · refine ⟨x,hYes.2.1,θ,?_⟩
    intro hEq
    exact hNo ⟨hYes.1,hYes.2.1,hEq.symm ▸ hYes.2.2⟩

private theorem uniform_contact_spectral_band {rho : ℝ}
    (hRoot : anchorRadialNumerator rho = 0) :
    let k := (3*leadingGap rho 1/(2*anchorScaleCoefficient rho 1))^((5 : ℝ)⁻¹)
    let H (t : ℝ) := contactHessian rho (t,k)
    let Q (t : ℝ) := contactInfimum rho (t,k)
    ∃ β > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ∃ y ∈ cappedUnitDirections, H t y = Q t ∧
        ∃ dHigh : ℝ × ℝ, euclideanSquare dHigh = 1 ∧
          ∀ ε ∈ Ioo 0 β, Q t < Q t+ε*t^2 ∧ Q t+ε*t^2 < H t (y.1,dHigh) := by
  intro k H Q
  obtain ⟨hRho,_,_,_,hk,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  let G := jointSeparation rho (0,k,k)
  have hG : 0 < G := by
    obtain ⟨_,_,hp,_⟩ :=
      moving_joint_profile_extension (w := k) (q := k) hRho hk.ne'
    simpa [G,movingCap] using hp
  obtain ⟨R,hR,α,hα,hModel⟩ :=
    moving_cap_joint_depth_direction_error hRoot (G/2) (half_pos hG)
  let F := 𝓝[>] (0 : ℝ)
  have hPath : Tendsto (fun t : ℝ => (t,k)) F (𝓝 ((0,k) : ℝ × ℝ)) :=
    (show ContinuousAt (fun t : ℝ => (t,k)) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  have hSmall : ∀ᶠ t in F, t < 1 :=
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds zero_lt_one)
  refine ⟨G/2,half_pos hG,?_⟩
  filter_upwards [hPath.eventually hModel,hPos,hSmall] with t hModel ht htSmall
  obtain ⟨y,hy,hyQ,_,hComp,hLocal,hNear⟩ := hModel ht
  let x := scaledDepth t y.1
  let d : ℝ × ℝ := (-y.2.2,y.2.1)
  have hd : euclideanSquare d = 1 := by
    have h := hy.2
    unfold euclideanSquare at *
    dsimp [d]
    linarith only [h,show (-y.2.2)^2 = y.2.2^2 by ring]
  have hx := (hNear y hy (by
    rw [hyQ]
    exact lt_add_of_pos_right _ (mul_pos hα (sq_pos_of_pos ht)))).1
  have hRes := (hLocal x hx (scaledDepth_feasible ht hy.1) d hd).2
  have hDet : y.2.1*d.2-y.2.2*d.1 = 1 := by
    have h := hy.2
    unfold euclideanSquare at h
    dsimp [d]
    linarith only [h, show y.2.1*y.2.1-y.2.2*(-y.2.2) = y.2.1^2+y.2.2^2 by ring]
  have hMu : (movingGradient rho ((t,k),x)).2*(x.2-x.1) = 0 := by
    change (movingGradient rho ((t,k),x)).2*(x.1-x.2) = 0 at hComp
    linear_combination -hComp
  change |(H t (depths (t,x),d)-Q t)/t^2 -
      ((movingGradient rho ((t,k),x)).2*(x.2-x.1)
        + 5*anchorScaleCoefficient rho 1*(x.1-x.1)^2
        + radialCoefficient rho rho 1*(x.2-x.2)^2
        + G*((y.2.1*d.2-y.2.2*d.1)/t)^2)| ≤
      G/2*((x.1-x.1)^2+(x.2-x.2)^2+((y.2.1*d.2-y.2.2*d.1)/t)^2) at hRes
  rw [show depths (t,x) = y.1 from scaledDepth_inverse ht.ne' y.1,hMu,hDet] at hRes
  simp only [sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_add,div_pow,one_pow] at hRes
  have hTSq : 0 < t^2 := sq_pos_of_pos ht
  have hDivide : ∀ a : ℝ, a*(1/t^2) = a/t^2 := fun a => by ring
  have hRes' := (abs_le.mp hRes).1
  simp only [hDivide] at hRes'
  have hG' : G/t^2 = 2*((G/2)/t^2) := by ring
  have hGapScaled : (G/2)/t^2 ≤ (H t (y.1,d)-Q t)/t^2 := by
    linarith only [hRes',hG']
  have hGap := (div_le_div_iff_of_pos_right hTSq).mp hGapScaled
  refine ⟨y,hy,hyQ,d,hd,fun ε hε => ⟨lt_add_of_pos_right _ (mul_pos hε.1 hTSq),?_⟩⟩
  have hScale : t^2 < 1 := by nlinarith only [ht,htSmall,mul_pos ht (sub_pos.mpr htSmall)]
  have hεScale : ε*t^2 < G/2 :=
    (mul_lt_of_lt_one_right hε.1 hScale).trans hε.2
  linarith only [hGap,hεScale]

/-- At contact the inverse branches disagree on a set of positive volume for any
threshold between two attainable directional values at one depth. A common
small-scale neighborhood also works for every sufficiently small scaled excess. -/
theorem moving_cap_contact_prescribed_branch_disagreement :
    let read (input : (ℝ × ℝ) × ℝ) := angleDirection input.1 input.2
    ∀ {rho : ℝ}, anchorRadialNumerator rho = 0 →
    let k := (3 * leadingGap rho 1 / (2 * anchorScaleCoefficient rho 1)) ^ ((5 : ℝ)⁻¹)
    let H (t : ℝ) := contactHessian rho (t,k)
    let Q (t : ℝ) := contactInfimum rho (t,k)
    ∃ β > 0, ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ d : ℝ × ℝ, euclideanSquare d = 1 →
      ∀ L : ℝ,
        ((∃ x ∈ depthTriangle 1, ∃ dLow dHigh : ℝ × ℝ,
          euclideanSquare dLow = 1 ∧ euclideanSquare dHigh = 1 ∧
            H t (x,dLow) < L ∧ L < H t (x,dHigh)) ∨
          (∃ ε ∈ Ioo 0 β, L = Q t + ε * t^2)) →
        let gate : Set ((ℝ × ℝ) × ℝ) :=
          {z | z.1 ∈ depthTriangle 1 ∧ H t (z.1,read (d,z.2)) < L}
        let plus := branchGate t (fun b => Real.arcsin (t*b)) gate
        let minus := branchGate t (fun b => Real.pi - Real.arcsin (t*b)) gate
        0 < (volume : Measure ((ℝ × ℝ) × ℝ)) ((plus \ minus) ∪ (minus \ plus)) := by
  intro read rho hRoot k H Q
  obtain ⟨hRho,_,_,_,_,_⟩ := moving_stationary_branch hRoot (k := k) rfl
  obtain ⟨β,hβ,hBand⟩ := uniform_contact_spectral_band hRoot
  let F := 𝓝[>] (0 : ℝ)
  have hPath : Tendsto (fun t : ℝ => (t,k)) F (𝓝 ((0,k) : ℝ × ℝ)) :=
    (show ContinuousAt (fun t : ℝ => (t,k)) 0 by fun_prop).tendsto.mono_left nhdsWithin_le_nhds
  have hCap : ∀ᶠ t in F, capAt rho (t,k) ∈ Icc 0 1 :=
    (hPath.eventually (capAt_admissible hRho)).mono fun _ h => ⟨h.1.1.le,h.1.2.le⟩
  have hPos : ∀ᶠ t in F, 0 < t := self_mem_nhdsWithin
  refine ⟨β,hβ,?_⟩
  filter_upwards [midpoint_supplies_contrast hRoot,hBand,hCap,hPos] with t hWitness hBand hCap ht
  intro d hd L hThreshold
  obtain ⟨x₀,hx₀,θ,hDiff⟩ := hWitness d hd
  rcases hThreshold with ⟨x,hx,dLow,dHigh,hdLow,hdHigh,hLo,hHi⟩ | ⟨ε,hε,rfl⟩
  · exact prescribed_positive_volume_of_bracket ht hCap hx hx₀ hd hdLow hdHigh hLo hHi hDiff
  · obtain ⟨y,hy,hyQ,dHigh,hdHigh,hLocal⟩ := hBand
    obtain ⟨hLo,hHi⟩ := hLocal ε hε
    have hBelow : H t (y.1,y.2) < Q t + ε*t^2 := by
      change H t (y.1,y.2) = Q t at hyQ
      rwa [hyQ]
    exact prescribed_positive_volume_of_bracket ht hCap hy.1 hx₀ hd hy.2 hdHigh hBelow hHi hDiff

end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactPrescribedBranchDisagreement
