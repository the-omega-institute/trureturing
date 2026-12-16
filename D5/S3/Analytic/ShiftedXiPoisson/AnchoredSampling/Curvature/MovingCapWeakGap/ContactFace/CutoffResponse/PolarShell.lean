/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/PolarShell
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/PolarShell
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Elliptic polar integration of clipped planar energy shells. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.RadialShell
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.PolarShell

noncomputable section

open Set MeasureTheory Real
open Real Set
open MeasureTheory Filter Topology
open Set MeasureTheory Filter Real Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.RadialShell

private theorem ellipse_tangent_cleanup {H D : ℝ} (hH : 0 < H) (hD : 0 < D) :
    let a := H * D / (H + D)
    let A := √a / √H
    let B := √a / √D
    let cut (θ : ℝ) := A * cos θ - B * sin θ
    (∀ θ : ℝ, cut θ ≤ 1) ∧ (volume : Measure ℝ) (Ioo (-π) π ∩ {θ | cut θ = 1}) = 0 := by
  intro a A B cut
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : 0 < A := div_pos (sqrt_pos.mpr ha) (sqrt_pos.mpr hH)
  have hB : 0 < B := div_pos (sqrt_pos.mpr ha) (sqrt_pos.mpr hD)
  have hSum : A^2 + B^2 = 1 := by
    dsimp only [A, B]
    rw [div_pow, div_pow, sq_sqrt ha.le, sq_sqrt hH.le, sq_sqrt hD.le]
    dsimp only [a]
    field_simp
    ring
  have hAlgebra (θ : ℝ) : 2 * (1 - cut θ) = (cos θ - A)^2 + (sin θ + B)^2 := by
    dsimp [cut]
    linarith only [hSum, sin_sq_add_cos_sq θ, show
      (cos θ - A)^2 + (sin θ + B)^2 =
        cos θ^2 + sin θ^2 + (A^2 + B^2) - 2 * (A * cos θ - B * sin θ) by ring]
  have hLe (θ : ℝ) : cut θ ≤ 1 := by
    linarith only [hAlgebra θ, sq_nonneg (cos θ - A), sq_nonneg (sin θ + B)]
  refine ⟨hLe, ?_⟩
  let tang := Ioo (-π) π ∩ {θ | cut θ = 1}
  have hT (θ : ℝ) (hθ : θ ∈ tang) : cos θ = A ∧ sin θ = -B ∧ -θ ∈ Icc 0 π := by
    have hEq : cut θ = 1 := hθ.2
    have hP := hAlgebra θ
    have hC : cos θ = A := by
      nlinarith only [hP, hEq, sq_nonneg (sin θ + B), sq_nonneg (cos θ - A)]
    have hS : sin θ = -B := by
      nlinarith only [hP, hEq, sq_nonneg (sin θ + B), sq_nonneg (cos θ - A)]
    have hN : θ < 0 := by
      by_contra! hN
      have hPos := sin_nonneg_of_nonneg_of_le_pi hN hθ.1.2.le
      linarith only [hB, hS, hPos]
    exact ⟨hC, hS, neg_nonneg.mpr hN.le, (neg_le).2 hθ.1.1.le⟩
  by_cases hEmpty : tang = ∅
  · change volume tang = 0
    simp [hEmpty]
  · obtain ⟨θ, hθ⟩ := Set.nonempty_iff_ne_empty.mpr hEmpty
    have hOne : tang ⊆ ({θ} : Set ℝ) := by
      intro z hz
      have hz' := hT z hz
      have hθ' := hT θ hθ
      have hCos : cos (-z) = cos (-θ) := by rw [cos_neg, cos_neg, hz'.1, hθ'.1]
      have hEq := strictAntiOn_cos.injOn hz'.2.2 hθ'.2.2 hCos
      exact Set.mem_singleton_iff.mpr (neg_injective hEq)
    change volume tang = 0
    exact measure_mono_null hOne (measure_singleton θ)

private theorem polar_cutoff_coefficient {H D G k : ℝ} (hH : 0 < H) (hD : 0 < D) (hG : 0 < G) :
    let a := H * D / (H + D)
    let radialWeight (r θ : ℝ) := 8 * D * k * r * |sin θ| / (√D * G) * (r / (√H * √D))
    (∫ θ in (-π)..π, radialWeight (√a) θ / (2 * √a)) = 16 * k * √a / (G * √H) := by
  intro a W
  have ha : 0 < a := by dsimp [a]; positivity
  let K := 4 * k * √a / (G * √H)
  have hForm (x : ℝ) : W (√a) x / (2 * √a) = K * |sin x| := by
    dsimp only [W, K]
    have hD₀ : √D ≠ 0 := (sqrt_pos.mpr hD).ne'
    have hH₀ : √H ≠ 0 := (sqrt_pos.mpr hH).ne'
    have ha₀ : √a ≠ 0 := (sqrt_pos.mpr ha).ne'
    field_simp [hD₀, hH₀, ha₀, hG.ne']
    rw [Real.sq_sqrt hD.le]
    ring
  simp only [hForm]
  rw [intervalIntegral.integral_const_mul]
  have hNeg : ∫ θ in (-π)..0, |sin θ| = 2 := by
    calc
      _ = ∫ θ in (-π)..0, -(sin θ) := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le (neg_nonpos.mpr pi_pos.le)]
        intro x hx
        exact abs_of_nonpos (sin_nonpos_of_nonpos_of_neg_pi_le hx.2 hx.1)
      _ = 2 := by rw [intervalIntegral.integral_neg, integral_sin]; norm_num
  have hPos : ∫ θ in (0:ℝ)..π, |sin θ| = 2 := by
    calc
      _ = ∫ θ in (0:ℝ)..π, sin θ := by
        apply intervalIntegral.integral_congr
        rw [uIcc_of_le pi_pos.le]
        intro x hx
        exact abs_of_nonneg (sin_nonneg_of_nonneg_of_le_pi hx.1 hx.2)
      _ = 2 := by rw [integral_sin]; norm_num
  have hAbs : (∫ θ in (-π)..π, |sin θ|) = 4 := by
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (continuous_sin.abs.intervalIntegrable (-π) 0) (continuous_sin.abs.intervalIntegrable 0 π)]
    rw [hNeg, hPos]
    norm_num
  rw [hAbs]
  dsimp [K]
  ring



private theorem polar_shell_integrals_tendsto {I : Type*} {F : Filter I} [F.IsCountablyGenerated]
    {H D G k Δ B : ℝ} (hH : 0 < H) (hD : 0 < D) (hG : 0 < G)
    {shell : I → ℝ × ℝ → ℝ} :
    let a := H * D / (H + D)
    let μ := (volume : Measure ℝ).restrict (Ioo (-π) π)
    let ν := (volume : Measure ℝ).restrict (Icc 0 1)
    let density (θ : ℝ) := (8 * D * k * √a * |sin θ| / (√D * G) * (√a / (√H * √D))) / (2 * √a)
    (∀ᶠ i in F, AEStronglyMeasurable (shell i) (μ.prod ν)) →
    (∀ᶠ i in F, ∀ᵐ z ∂μ.prod ν, ‖shell i z‖ ≤ B) →
    (∀ᵐ z ∂μ.prod ν, Tendsto (fun i => shell i z) F (𝓝 (density z.1 * Δ))) →
    Tendsto (fun i => ∫ z, shell i z ∂μ.prod ν) F (𝓝 ((16 * k * √a / (G * √H)) * Δ)) := by
  intro a μ ν density hMeas hBound hPoint
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr (by
    exact (measure_mono Ioo_subset_Icc_self |>.trans_lt isCompact_Icc.measure_lt_top).ne)
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hInt : Integrable (fun _ : ℝ × ℝ => B) (μ.prod ν) := integrable_const B
  have hConv := tendsto_integral_filter_of_dominated_convergence (fun _ => B) hMeas hBound hInt hPoint
  have hValue : (∫ z, density z.1 * Δ ∂μ.prod ν) = (16 * k * √a / (G * √H)) * Δ := by
    rw [integral_prod_mul (μ := μ) (ν := ν) density (fun _ : ℝ => Δ), integral_const, smul_eq_mul]
    have hν : ν.real univ = 1 := by
      simp [ν, measureReal_restrict_apply MeasurableSet.univ]
    rw [hν, one_mul]
    congr 1
    change (∫ θ in Ioo (-π) π, density θ) = _
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith only [pi_pos])]
    exact polar_cutoff_coefficient hH hD hG
  rw [hValue] at hConv
  exact hConv

private theorem normalized_elliptic_shell_tendsto
    {ι : Type*} {F : Filter ι} [F.IsCountablyGenerated]
    {H D G k Δ R K : ℝ} (hH : 0 < H) (hD : 0 < D) (hG : 0 < G) (hk : 0 ≤ k)
    (hΔ : 0 < Δ) (hK : 0 ≤ K)
    {f f' weight : ι → ℝ × ℝ → ℝ → ℝ}
    {b₁ b₂ step err cap : ι → ℝ} :
    let a := H * D / (H + D)
    let angles := Ioo (-π) π
    let samples := Icc (0:ℝ) 1
    let μ := (volume : Measure ℝ).restrict angles
    let ν := (volume : Measure ℝ).restrict samples
    let angleCut (θ : ℝ) := cos θ / √H - sin θ / √D
    let modelWeight (θ r : ℝ) := 8 * D * k * r * |sin θ| / (√D * G) * (r / (√H * √D))
    let shell (i : ι) (z : ℝ × ℝ) :=
      {r | r ∈ Icc 0 R ∧ b₁ i ≤ f i z r ∧ f i z r < b₂ i} ∩ {r | r * angleCut z.1 ≤ cap i}
    let mass (i : ι) (z : ℝ × ℝ) := (∫ r in shell i z, weight i z r) / step i
    √a < R → Tendsto cap F (𝓝 1) →
    Tendsto b₁ F (𝓝 a) → Tendsto b₂ F (𝓝 a) → Tendsto step F (𝓝 0) → Tendsto err F (𝓝 0) →
    (∀ᶠ i in F, AEStronglyMeasurable (mass i) (μ.prod ν)) →
    (∀ᶠ i in F, 0 < step i ∧ 0 ≤ err i ∧ b₂ i - b₁ i = step i * Δ ∧
      ∀ z ∈ angles ×ˢ samples, ContinuousOn (weight i z) (Icc 0 R) ∧
        ∀ r ∈ Icc 0 R, |f i z r - r^2| ≤ err i ∧ HasDerivAt (f i z) (f' i z r) r ∧
          |f' i z r - 2 * r| ≤ err i ∧ |weight i z r - modelWeight z.1 r| ≤ err i ∧
          0 ≤ weight i z r ∧ weight i z r ≤ K) →
    Tendsto (fun i => ∫ z, mass i z ∂μ.prod ν) F (𝓝 ((16 * k * √a / (G * √H)) * Δ)) := by
  intro a angles samples μ ν angleCut modelWeight shell mass hR hc hb₁ hb₂ hs he hMeas hData
  have ha : 0 < a := by dsimp [a]; positivity
  have hr₀ : 0 < √a := sqrt_pos.mpr ha
  have hR₀ := hr₀.le.trans hR.le
  have hCutForm (θ : ℝ) :
      √a * angleCut θ = √a / √H * cos θ - (√a / √D) * sin θ := by dsimp [angleCut]; ring
  have hGoodθ : ∀ᵐ θ ∂μ, √a * angleCut θ < 1 := by
    obtain ⟨hLe, hNull⟩ := ellipse_tangent_cleanup hH hD
    have hNull' : μ {θ | √a * angleCut θ = 1} = 0 := by
      change (volume : Measure ℝ).restrict angles {θ | √a * angleCut θ = 1} = 0
      have hMeas : Measurable (fun θ => √a * angleCut θ) := by unfold angleCut; fun_prop
      have hSet : MeasurableSet {θ | √a * angleCut θ = 1} := hMeas (measurableSet_singleton 1)
      rw [Measure.restrict_apply hSet, inter_comm]
      simpa only [angles, hCutForm] using hNull
    have hNe : ∀ᵐ θ ∂μ, √a * angleCut θ ≠ 1 := by
      rw [ae_iff]
      simpa only [not_not] using hNull'
    exact hNe.mono fun θ h => lt_of_le_of_ne (hCutForm θ ▸ hLe θ) h
  have hGood : ∀ᵐ z ∂μ.prod ν, z ∈ angles ×ˢ samples ∧ √a * angleCut z.1 < 1 := by
    have hMeas : Measurable (fun z : ℝ × ℝ => √a * angleCut z.1) := by unfold angleCut; fun_prop
    have hSet : MeasurableSet {z : ℝ × ℝ | z ∈ angles ×ˢ samples ∧ √a * angleCut z.1 < 1} :=
      (measurableSet_Ioo.prod measurableSet_Icc).inter
        (measurableSet_lt hMeas measurable_const)
    apply (Measure.ae_prod_iff_ae_ae hSet).mpr
    filter_upwards [ae_restrict_mem (μ := volume) (s := angles) measurableSet_Ioo, hGoodθ] with θ hθ hcut
    exact (ae_restrict_mem (μ := volume) (s := samples) measurableSet_Icc).mono fun u hu => ⟨⟨hθ, hu⟩, hcut⟩
  refine polar_shell_integrals_tendsto hH hD hG
    (B := K * (Δ / √(a / 2))) hMeas ?_ ?_
  · let E (i : ι) := max |b₁ i - a| |b₂ i - a| + err i + step i
    have hE : Tendsto E F (𝓝 0) := by
      have h₁ : Tendsto (fun i => |b₁ i - a|) F (𝓝 0) := by simpa only [sub_self, abs_zero] using (hb₁.sub_const a).abs
      have h₂ : Tendsto (fun i => |b₂ i - a|) F (𝓝 0) := by simpa only [sub_self, abs_zero] using (hb₂.sub_const a).abs
      simpa only [add_zero, max_self] using ((h₁.max h₂).add he).add hs
    have hTop : Tendsto (fun i => a + E i) F (𝓝 a) := by
      simpa only [add_zero] using (tendsto_const_nhds (x := a)).add hE
    have hSquare : a < R^2 := by
      rw [← sq_sqrt ha.le, sq_lt_sq, abs_of_nonneg hr₀.le, abs_of_nonneg hR₀]
      exact hR
    filter_upwards [hData, hE.eventually (Iio_mem_nhds (half_pos ha)),
      he.eventually (Iio_mem_nhds (sqrt_pos.mpr (half_pos ha))),
      hTop.eventually (Iio_mem_nhds hSquare)] with i h hErr hDer hBound
    filter_upwards [hGood] with z hz
    obtain ⟨hStep, hErr₀, hGap, hAll⟩ := h
    obtain ⟨hCont, hRates⟩ := hAll z hz.1
    have hTop' : a + max |b₁ i - a| |b₂ i - a| + err i + step i ≤ R^2 := by
      change a + E i < R^2 at hBound
      dsimp [E] at hBound
      linarith only [hBound]
    rw [Real.norm_eq_abs]
    exact normalized_clipped_quadratic_shell_le ha hR₀ hΔ.le hStep hErr₀ hK hGap
      hDer.le hErr.le hTop' hCont
      (fun r hr => let h := hRates r hr; ⟨h.1, h.2.1, h.2.2.1,
        (abs_of_nonneg h.2.2.2.2.1).symm ▸ h.2.2.2.2.2⟩)
  · filter_upwards [hGood] with z hz
    have hContinuous : Continuous (modelWeight z.1) := by unfold modelWeight; fun_prop
    have hNonneg : 0 ≤ modelWeight z.1 (√a) := by unfold modelWeight; positivity
    have hLocal : ∀ᶠ i in F, 0 < step i ∧ 0 ≤ err i ∧ b₂ i - b₁ i = step i * Δ ∧
        ContinuousOn (weight i z) (Icc 0 R) ∧ ∀ r ∈ Icc 0 R,
          |f i z r - r^2| ≤ err i ∧ HasDerivAt (f i z) (f' i z r) r ∧
            |f' i z r - 2 * r| ≤ err i ∧ |weight i z r - modelWeight z.1 r| ≤ err i ∧ 0 ≤ weight i z r :=
      hData.mono fun i h => by
        obtain ⟨hStep, hErr, hGap, hAll⟩ := h
        obtain ⟨hCont, hRates⟩ := hAll z hz.1
        exact ⟨hStep, hErr, hGap, hCont, fun r hr =>
          let h := hRates r hr
          ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1⟩⟩
    have h := normalized_clipped_quadratic_shell_tendsto ha hR hΔ hc hz.2.ne
      hContinuous hNonneg hb₁ hb₂ hs he hLocal
    rw [ite_eq_left hz.2] at h
    convert h using 2
    dsimp only [modelWeight]
    ring

private theorem scaled_plane_integral {u v : ℝ} (hu : 0 < u) (hv : 0 < v)
    (f : ℝ × ℝ → ℝ) :
    (∫ p, f p) = ∫ p : ℝ × ℝ, (u * v) * f (u * p.1, v * p.2) := by
  let A := (u • ContinuousLinearMap.id ℝ ℝ).prodMap (v • ContinuousLinearMap.id ℝ ℝ)
  have hApp (p : ℝ × ℝ) : A p = (u * p.1, v * p.2) := by rfl
  have hInj : Function.Injective A := by
    intro x y h
    rw [hApp, hApp] at h
    exact Prod.ext (mul_left_cancel₀ hu.ne' (congrArg Prod.fst h))
      (mul_left_cancel₀ hv.ne' (congrArg Prod.snd h))
  have hSurj : Function.Surjective A := by
    intro x
    refine ⟨(x.1 / u, x.2 / v), ?_⟩
    rw [hApp]
    apply Prod.ext
    · change u * (x.1 / u) = x.1
      field_simp [hu.ne']
    · change v * (x.2 / v) = x.2
      field_simp [hv.ne']
  have hDet : A.det = u * v := by
    change (LinearMap.prodMap (u • LinearMap.id : ℝ →ₗ[ℝ] ℝ)
      (v • LinearMap.id : ℝ →ₗ[ℝ] ℝ)).det = _
    rw [LinearMap.det_prodMap]
    simp [smul_eq_mul]
  have hJac := integral_image_eq_integral_abs_det_fderiv_smul
    (volume : Measure (ℝ × ℝ)) MeasurableSet.univ
      (fun x _ => (A.hasFDerivAt (x := x)).hasFDerivWithinAt) hInj.injOn f
  rw [image_univ, hSurj.range_eq, setIntegral_univ, setIntegral_univ, hDet,
    abs_of_pos (mul_pos hu hv)] at hJac
  rw [hJac]
  apply integral_congr_ae
  filter_upwards [] with p
  rw [hApp]
  exact smul_eq_mul _ _

private theorem elliptic_polar_integral {H D : ℝ} (hH : 0 < H) (hD : 0 < D)
    (f : ℝ × ℝ → ℝ) :
    (∫ p, f p) =
      ∫ p in polarCoord.target, (p.1 / (√H * √D)) *
        f (p.1 * cos p.2 / √H, p.1 * sin p.2 / √D) := by
  let u := (√H)⁻¹
  let v := (√D)⁻¹
  have hu : 0 < u := inv_pos.mpr (sqrt_pos.mpr hH)
  have hv : 0 < v := inv_pos.mpr (sqrt_pos.mpr hD)
  rw [scaled_plane_integral hu hv f, ← integral_comp_polarCoord_symm]
  apply integral_congr_ae
  filter_upwards [] with p
  change p.1 * ((u * v) * f (u * (p.1 * cos p.2), v * (p.1 * sin p.2))) = _
  dsimp [u, v]
  rw [show p.1 / (√H * √D) = p.1 * ((√H)⁻¹ * (√D)⁻¹) by rw [div_eq_mul_inv, mul_inv]]
  rw [div_eq_mul_inv, div_eq_mul_inv, mul_comm (p.1 * cos p.2), mul_comm (p.1 * sin p.2)]
  simp only [mul_assoc]


private theorem elliptic_polar_integral_on_radius {H D R : ℝ} (hH : 0 < H) (hD : 0 < D)
    (f : ℝ × ℝ → ℝ)
    (hSupport : ∀ p : ℝ × ℝ, R^2 < H * p.1^2 + D * p.2^2 → f p = 0)
    (hR : 0 ≤ R)
    (hInt : IntegrableOn (fun p : ℝ × ℝ =>
      (p.1 / (√H * √D)) * f (p.1 * cos p.2 / √H, p.1 * sin p.2 / √D)) (Icc 0 R ×ˢ Ioo (-π) π)) :
    (∫ p, f p) = ∫ θ in Ioo (-π) π, ∫ r in Icc 0 R,
      (r / (√H * √D)) * f (r * cos θ / √H, r * sin θ / √D) := by
  let F (p : ℝ × ℝ) := (p.1 / (√H * √D)) * f (p.1 * cos p.2 / √H, p.1 * sin p.2 / √D)
  have hSq (p : ℝ × ℝ) : H * (p.1 * cos p.2 / √H)^2 + D * (p.1 * sin p.2 / √D)^2 = p.1^2 := by
    rw [div_pow, div_pow, sq_sqrt hH.le, sq_sqrt hD.le]
    field_simp
    rw [cos_sq_add_sin_sq, mul_one]
  have hSupportF : ∀ p ∈ Ioi (0:ℝ) ×ˢ Ioo (-π) π,
      p ∉ Ioc 0 R ×ˢ Ioo (-π) π → F p = 0 := by
    intro p hp hq
    have hOutside : R < p.1 := lt_of_not_ge fun hp' => hq ⟨⟨hp.1, hp'⟩, hp.2⟩
    have h := hSupport (p.1 * cos p.2 / √H, p.1 * sin p.2 / √D)
      (by rw [hSq]; exact sq_lt_sq.mpr (by rwa [abs_of_nonneg hR, abs_of_pos hp.1]))
    simp only [F, h, mul_zero]
  have hRad : (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, F p) =
      ∫ p in Ioc (0:ℝ) R ×ˢ Ioo (-π) π, F p := by
    apply setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (measurableSet_Ioi.prod measurableSet_Ioo)
    · exact prod_mono (fun _ h => h.1) Subset.rfl
    · exact fun p hp => hSupportF p hp.1 hp.2
  rw [elliptic_polar_integral hH hD]
  change (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-π) π, F p) = _
  rw [hRad]
  simp only [Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hEq : (volume : Measure ℝ).restrict (Ioc 0 R) = volume.restrict (Icc 0 R) :=
    restrict_Ioc_eq_restrict_Icc
  rw [hEq]
  exact integral_prod_symm F (by simpa only [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using hInt)


private theorem elliptic_polar_unit_average {H D R : ℝ} (hH : 0 < H) (hD : 0 < D) (hR : 0 ≤ R)
    (f : (ℝ × ℝ) × ℝ → ℝ)
    (hSupport : ∀ p : ℝ × ℝ, ∀ u : ℝ, R^2 < H * p.1^2 + D * p.2^2 → f (p, u) = 0) :
    let μ := (volume : Measure ℝ).restrict (Ioo (-π) π)
    let ν := (volume : Measure ℝ).restrict (Icc 0 1)
    let ρ := (volume : Measure ℝ).restrict (Icc 0 R)
    let K (q : (ℝ × ℝ) × ℝ) :=
      (q.1.1 / (√H * √D)) * f ((q.1.1 * cos q.1.2 / √H, q.1.1 * sin q.1.2 / √D), q.2)
    Integrable f (volume.prod ν) → Integrable K ((ρ.prod μ).prod ν) →
    (∫ q, f q ∂volume.prod ν) = ∫ z, (∫ r, K ((r, z.1), z.2) ∂ρ) ∂μ.prod ν := by
  intro μ ν ρ K hInt hK
  let L (q : ℝ × (ℝ × ℝ)) := K ((q.1, q.2.1), q.2.2)
  have hP := measurePreserving_prodAssoc ρ μ ν
  have hL : Integrable L (ρ.prod (μ.prod ν)) := hP.symm.integrable_comp_of_integrable hK
  have hSlices := hL.integral_prod_right
  rw [integral_prod_symm f hInt, integral_prod_symm _ hSlices]
  apply integral_congr_ae
  filter_upwards [hK.prod_left_ae] with u hu
  have hIntegrable : IntegrableOn (fun p : ℝ × ℝ => K (p, u)) (Icc (0:ℝ) R ×ˢ Ioo (-π) π) := by
    simpa only [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] using hu
  exact elliptic_polar_integral_on_radius hH hD (fun p => f (p, u))
    (fun p hp => hSupport p u hp) hR hIntegrable

private noncomputable def viaEllipse (H D r θ : ℝ) : ℝ × ℝ :=
  (r * cos θ / √H, r * sin θ / √D)

private theorem ellipse_value_via_ellipse {H D : ℝ} (hH : 0 < H) (hD : 0 < D)
    (r θ : ℝ) :
    H * (viaEllipse H D r θ).1^2 + D * (viaEllipse H D r θ).2^2 = r^2 := by
  dsimp [viaEllipse]
  rw [div_pow, div_pow, sq_sqrt hH.le, sq_sqrt hD.le]
  field_simp
  rw [cos_sq_add_sin_sq, mul_one]

private theorem planar_cutoff_shell_polar_identity
    {ι : Type*} {H D R : ℝ} (hH : 0 < H) (hD : 0 < D) (hR₀ : 0 ≤ R)
    {energy : ι → (ℝ × ℝ) × ℝ → ℝ} {w : ι → ℝ × ℝ → ℝ}
    {b₁ b₂ step cap : ι → ℝ} :
    let angles := Ioo (-π) π
    let units := Icc (0:ℝ) 1
    let μ := (volume : Measure ℝ).restrict angles
    let ν := (volume : Measure ℝ).restrict units
    let P (z : ℝ × ℝ) (r : ℝ) := viaEllipse H D r z.1
    let radWeight (i : ι) (z : ℝ × ℝ) (r : ℝ) := (r / (√H * √D)) * w i (P z r)
    let Disk := {p : ℝ × ℝ | H * p.1^2 + D * p.2^2 ≤ R^2}
    let A (i : ι) := {q : (ℝ × ℝ) × ℝ |
      q.1 ∈ Disk ∧ q.1.1 - q.1.2 ≤ cap i ∧ b₁ i ≤ energy i q ∧ energy i q < b₂ i}
    let f (i : ι) := (A i).indicator (fun q => w i q.1)
    let angleCut (θ : ℝ) := cos θ / √H - sin θ / √D
    let shell (i : ι) (z : ℝ × ℝ) :=
      {r | r ∈ Icc 0 R ∧ b₁ i ≤ energy i (P z r, z.2) ∧ energy i (P z r, z.2) < b₂ i} ∩
        {r | r * angleCut z.1 ≤ cap i}
    let mass (i : ι) (z : ℝ × ℝ) := (∫ r in shell i z, radWeight i z r) / step i
    ∀ i, ContinuousOn (energy i) (Disk ×ˢ univ) → ContinuousOn (w i) Disk →
      Integrable (mass i) (μ.prod ν) ∧
      (∫ q, f i q ∂volume.prod ν) / step i = ∫ z, mass i z ∂μ.prod ν := by
  intro angles units μ ν P radWeight Disk A f angleCut shell mass
  classical
  let ρ := (volume : Measure ℝ).restrict (Icc 0 R)
  let L (i : ι) (q : (ℝ × ℝ) × ℝ) :=
    (q.1.1 / (√H * √D)) * f i (viaEllipse H D q.1.1 q.1.2, q.2)
  have hDisk : IsCompact Disk := by
    let B := max (R / √H) (R / √D)
    have hClosed : IsClosed Disk := isClosed_le (by fun_prop) continuous_const
    have hBound : Disk ⊆ Metric.closedBall (0 : ℝ × ℝ) B := by
      intro q hq
      have hQ : H * q.1^2 + D * q.2^2 ≤ R^2 := hq
      have hAbs (q : ℝ) (a : ℝ) (ha : 0 < a) (h : a * q^2 ≤ R^2) : |q| ≤ R / √a := by
        apply (le_div_iff₀ (sqrt_pos.mpr ha)).mpr
        apply le_of_sq_le_sq _ hR₀
        rw [mul_pow, sq_abs, sq_sqrt ha.le, mul_comm]
        exact h
      have hx := hAbs q.1 H hH (by nlinarith only [hQ, mul_nonneg hD.le (sq_nonneg q.2)])
      have hy := hAbs q.2 D hD (by nlinarith only [hQ, mul_nonneg hH.le (sq_nonneg q.1)])
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
      exact max_le (hx.trans (le_max_left ..)) (hy.trans (le_max_right ..))
    exact (isCompact_closedBall (0 : ℝ × ℝ) B).of_isClosed_subset hClosed hBound
  let Ext (i : ι) := (Disk ×ˢ (univ : Set ℝ)).piecewise (energy i) (fun _ => 0)
  have hExt (i : ι) (q : (ℝ × ℝ) × ℝ) (hq : q.1 ∈ Disk) : Ext i q = energy i q :=
    piecewise_eq_of_mem _ _ _ ⟨hq, trivial⟩
  have hInt : ∀ i, ContinuousOn (energy i) (Disk ×ˢ univ) ∧ ContinuousOn (w i) Disk → Measurable (Ext i) ∧ Integrable (f i) (volume.prod ν) ∧
      Integrable (L i) ((ρ.prod μ).prod ν) := by
    intro i hi
    have hExtMeas : Measurable (Ext i) := hi.1.measurable_piecewise continuous_const.continuousOn
      (hDisk.measurableSet.prod MeasurableSet.univ)
    let Wext := Disk.piecewise (w i) (fun _ => 0)
    have hWextMeas : Measurable Wext :=
      hi.2.measurable_piecewise continuous_const.continuousOn hDisk.measurableSet
    have hWext (q : ℝ × ℝ) (hq : q ∈ Disk) : Wext q = w i q := piecewise_eq_of_mem _ _ _ hq
    have hAeq : A i = {q : (ℝ × ℝ) × ℝ |
      q.1 ∈ Disk ∧ q.1.1 - q.1.2 ≤ cap i ∧ b₁ i ≤ Ext i q ∧ Ext i q < b₂ i} := by
      ext q
      change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
      exact and_congr_right (fun hq => by rw [hExt i q hq])
    have hAmeas : MeasurableSet (A i) := by
      rw [hAeq]
      exact (measurable_fst hDisk.measurableSet).inter
        ((measurableSet_le (measurable_fst.fst.sub measurable_fst.snd) measurable_const).inter
          (hExtMeas measurableSet_Ico))
    have hfext : f i = (A i).indicator (fun q => Wext q.1) := by
      funext q
      by_cases hq : q ∈ A i
      · rw [show f i q = w i q.1 from indicator_of_mem hq _, indicator_of_mem hq, hWext q.1 hq.1]
      · simp [f, hq]
    have hMeasF : Measurable (f i) := by
      rw [hfext]
      exact (hWextMeas.comp measurable_fst).indicator hAmeas
    obtain ⟨M, hM⟩ := (hDisk.image_of_continuousOn hi.2.abs).bddAbove
    let C := max 0 M
    have hC : 0 ≤ C := le_max_left ..
    have hfBound (q : (ℝ × ℝ) × ℝ) : |f i q| ≤ C := by
      by_cases hq : q ∈ A i
      · rw [show f i q = w i q.1 from indicator_of_mem hq _]
        exact (hM ⟨q.1, hq.1, rfl⟩).trans (le_max_right ..)
      · simp [f, hq, hC]
    let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    let _ : IsFiniteMeasure ρ := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
      (ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono Ioo_subset_Icc_self))
    have hVolFin : (volume.prod ν) (Disk ×ˢ (univ : Set ℝ)) ≠ ⊤ := by
      rw [Measure.prod_prod]
      exact ENNReal.mul_ne_top hDisk.measure_lt_top.ne (measure_ne_top _ _)
    have hfInt : Integrable (f i) (volume.prod ν) := by
      apply ((integrableOn_const (C := C) hVolFin).integrable_indicator
        (hDisk.measurableSet.prod MeasurableSet.univ)).mono' hMeasF.aestronglyMeasurable
      filter_upwards [] with q
      rw [Real.norm_eq_abs]
      by_cases hq : q ∈ Disk ×ˢ (univ : Set ℝ)
      · simpa only [indicator_of_mem hq] using hfBound q
      · have hn : q ∉ A i := fun h => hq ⟨h.1, trivial⟩
        simp [f, hn, indicator_of_notMem hq]
    have hMeasL : Measurable (L i) := by unfold L viaEllipse; fun_prop
    refine ⟨hExtMeas, hfInt, ?_⟩
    apply (integrable_const (R / (√H * √D) * C)).mono' hMeasL.aestronglyMeasurable
    have hr := ae_restrict_mem (μ := volume) (s := Icc (0:ℝ) R) measurableSet_Icc
    have hr' : ∀ᵐ z ∂ρ.prod μ, z.1 ∈ Icc (0:ℝ) R :=
      (Measure.ae_prod_iff_ae_ae (measurable_fst measurableSet_Icc)).mpr
        (hr.mono fun _ h => .of_forall fun _ => h)
    have hr'' : ∀ᵐ z ∂(ρ.prod μ).prod ν, z.1.1 ∈ Icc (0:ℝ) R :=
      (Measure.ae_prod_iff_ae_ae (measurable_fst.fst measurableSet_Icc)).mpr
        (hr'.mono fun _ h => .of_forall fun _ => h)
    filter_upwards [hr''] with q hq
    rw [Real.norm_eq_abs]
    change |q.1.1 / (√H * √D) * f i _| ≤ R / (√H * √D) * C
    rw [abs_mul, abs_of_nonneg (div_nonneg hq.1 (by positivity))]
    exact mul_le_mul (div_le_div_of_nonneg_right hq.2 (by positivity)) (hfBound _) (abs_nonneg _) (by positivity)
  have hSupport (i : ι) (p : ℝ × ℝ) (u : ℝ) (hp : R^2 < H * p.1^2 + D * p.2^2) :
      f i (p, u) = 0 :=
    indicator_of_notMem (fun h => hp.not_ge h.1) _
  have hSection (i : ι) (hEnergy : Measurable (Ext i)) (z : ℝ × ℝ) :
      (∫ r, L i ((r, z.1), z.2) ∂ρ) = ∫ r in shell i z, radWeight i z r := by
    let S := {r : ℝ | b₁ i ≤ Ext i (P z r, z.2) ∧ Ext i (P z r, z.2) < b₂ i} ∩
      {r | r * angleCut z.1 ≤ cap i}
    have hClip (r : ℝ) :
        (P z r).1 - (P z r).2 = r * angleCut z.1 := by dsimp [P, viaEllipse, angleCut]; ring
    have hRadius (r : ℝ) (hr : r ∈ Icc 0 R) : P z r ∈ Disk := by
      change H * (viaEllipse H D r z.1).1^2 + D * (viaEllipse H D r z.1).2^2 ≤ R^2
      rw [ellipse_value_via_ellipse hH hD]
      exact pow_le_pow_left₀ hr.1 hr.2 _
    have hSet : shell i z = Icc 0 R ∩ S := by
      ext r
      simp only [shell, S, mem_inter_iff, mem_ofPred_eq]
      by_cases hr : r ∈ Icc 0 R
      · rw [hExt i (P z r, z.2) (hRadius r hr)]
        tauto
      · tauto
    have hGraph : Measurable (fun r : ℝ => (P z r, z.2)) := by unfold P viaEllipse; fun_prop
    have hFin : MeasurableSet S := (hEnergy.comp hGraph measurableSet_Ico).inter
      (measurableSet_le (measurable_id.mul_const _) measurable_const)
    rw [hSet, inter_comm, ← Measure.restrict_restrict hFin, ← integral_indicator hFin]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) (s := Icc 0 R) measurableSet_Icc] with r hr
    have hTest : ((P z r, z.2) ∈ A i) ↔ r ∈ S := by
      change (P z r ∈ Disk ∧ (P z r).1 - (P z r).2 ≤ _ ∧ _ ≤ _ ∧ _ < _) ↔ r ∈ S
      rw [hClip]
      simp only [hRadius r hr, true_and, S, mem_inter_iff, mem_ofPred_eq, hExt i (P z r, z.2) (hRadius r hr)]
      tauto
    change (r / (√H * √D)) * f i (P z r, z.2) = S.indicator (radWeight i z) r
    by_cases h : r ∈ S
    · rw [indicator_of_mem h]
      change _ * (A i).indicator _ (P z r, z.2) = _
      rw [indicator_of_mem (hTest.mpr h)]
    · rw [indicator_of_notMem h]
      change _ * (A i).indicator _ (P z r, z.2) = _
      rw [indicator_of_notMem (fun hp => h (hTest.mp hp)), mul_zero]
  intro i hEnergy hWeight
  have hi := hInt i ⟨hEnergy,hWeight⟩
  let T (q : ℝ × ℝ × ℝ) := L i ((q.1, q.2.1), q.2.2)
  have hT : Integrable T (ρ.prod (μ.prod ν)) :=
    (measurePreserving_prodAssoc ρ μ ν).symm.integrable_comp_of_integrable hi.2.2
  refine ⟨?_,?_⟩
  · simpa only [T, mass, hSection i hi.1] using hT.integral_prod_right.div_const (step i)
  have hAvg : (∫ q, f i q ∂volume.prod ν) = ∫ z, (∫ r, L i ((r, z.1), z.2) ∂ρ) ∂μ.prod ν :=
    elliptic_polar_unit_average hH hD hR₀ (f i) (hSupport i) hi.2.1 hi.2.2
  rw [hAvg, ← integral_div]
  apply integral_congr_ae
  filter_upwards [] with z
  change (∫ r, L i ((r, z.1), z.2) ∂ρ) / step i = (∫ r in shell i z, radWeight i z r) / step i
  rw [hSection i hi.1 z]

theorem normalized_planar_cutoff_shell_tendsto
    {ι : Type*} {F : Filter ι} [F.IsCountablyGenerated]
    {H D G k Δ R K : ℝ} (hH : 0 < H) (hD : 0 < D) (hG : 0 < G) (hk : 0 ≤ k)
    (hΔ : 0 < Δ) (hK : 0 ≤ K)
    {energy : ι → (ℝ × ℝ) × ℝ → ℝ} {derivative : ι → ℝ × ℝ → ℝ → ℝ}
    {w : ι → ℝ × ℝ → ℝ}
    {b₁ b₂ step err cap : ι → ℝ} :
    let a := H * D / (H + D)
    let angles := Ioo (-π) π
    let units := Icc (0:ℝ) 1
    let μ := (volume : Measure ℝ).restrict angles
    let ν := (volume : Measure ℝ).restrict units
    let ρ := (volume : Measure ℝ).restrict (Icc 0 R)
    let P (z : ℝ × ℝ) (r : ℝ) := viaEllipse H D r z.1
    let radWeight (i : ι) (z : ℝ × ℝ) (r : ℝ) := (r / (√H * √D)) * w i (P z r)
    let modelWeight (θ r : ℝ) := 8 * D * k * r * |sin θ| / (√D * G) * (r / (√H * √D))
    let Disk := {p : ℝ × ℝ | H * p.1^2 + D * p.2^2 ≤ R^2}
    let A (i : ι) := {q : (ℝ × ℝ) × ℝ |
      q.1 ∈ Disk ∧ q.1.1 - q.1.2 ≤ cap i ∧ b₁ i ≤ energy i q ∧ energy i q < b₂ i}
    let f (i : ι) := (A i).indicator (fun q => w i q.1)
    let L (i : ι) (q : (ℝ × ℝ) × ℝ) :=
      (q.1.1 / (√H * √D)) * f i ((viaEllipse H D q.1.1 q.1.2), q.2)
    √a < R → Tendsto cap F (𝓝 1) →
    Tendsto b₁ F (𝓝 a) → Tendsto b₂ F (𝓝 a) → Tendsto step F (𝓝 0) → Tendsto err F (𝓝 0) →
    (∀ᶠ i in F, ContinuousOn (energy i) (Disk ×ˢ univ) ∧ ContinuousOn (w i) Disk) →
    (∀ᶠ i in F, 0 < step i ∧ 0 ≤ err i ∧ b₂ i - b₁ i = step i * Δ ∧
      ∀ z ∈ angles ×ˢ units, ContinuousOn (radWeight i z) (Icc 0 R) ∧
        ∀ r ∈ Icc 0 R,
          |energy i (P z r, z.2) - r^2| ≤ err i ∧
          HasDerivAt (fun r => energy i (P z r, z.2)) (derivative i z r) r ∧
          |derivative i z r - 2 * r| ≤ err i ∧
          |radWeight i z r - modelWeight z.1 r| ≤ err i ∧
          0 ≤ radWeight i z r ∧ radWeight i z r ≤ K) →
    Tendsto (fun i => (∫ q, f i q ∂volume.prod ν) / step i) F
      (𝓝 ((16 * k * √a / (G * √H)) * Δ)) := by
  intro a angles units μ ν _ρ P radWeight _modelWeight Disk _A f _L hR hc hb₁ hb₂ hs he hCont hData
  have hR₀ : 0 ≤ R := (sqrt_nonneg a).trans hR.le
  let angleCut (θ : ℝ) := cos θ / √H - sin θ / √D
  let shell (i : ι) (z : ℝ × ℝ) :=
    {r | r ∈ Icc 0 R ∧ b₁ i ≤ energy i (P z r, z.2) ∧ energy i (P z r, z.2) < b₂ i} ∩
      {r | r * angleCut z.1 ≤ cap i}
  let mass (i : ι) (z : ℝ × ℝ) := (∫ r in shell i z, radWeight i z r) / step i
  have hInt : ∀ᶠ i in F, Integrable (mass i) (μ.prod ν) ∧
      (∫ q, f i q ∂volume.prod ν) / step i = ∫ z, mass i z ∂μ.prod ν := by
    filter_upwards [hCont] with i hi
    exact planar_cutoff_shell_polar_identity hH hD hR₀ (energy := energy) (w := w)
      (b₁ := b₁) (b₂ := b₂) (step := step) (cap := cap) i hi.1 hi.2
  have hMeas := hInt.mono fun _ hi => hi.1.aestronglyMeasurable
  have hConv := normalized_elliptic_shell_tendsto hH hD hG hk hΔ hK
    (f := fun i z r => energy i (P z r, z.2)) (f' := derivative) (weight := radWeight)
    hR hc hb₁ hb₂ hs he hMeas hData
  exact hConv.congr' (hInt.mono fun _ hi => hi.2.symm)


end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.PolarShell
