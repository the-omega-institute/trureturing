/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/BandRate
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/CutoffResponse/BandRate
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: Uniform linear error for clipped planar energy shells. -/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.PolarShell
import Mathlib.Tactic
import Batteries.Tactic.OpenPrivate
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.RadialShell
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Function.Jacobian

set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.BandRate

noncomputable section

open Set MeasureTheory Real
open Real Set
open MeasureTheory Filter Topology
open Set MeasureTheory Filter Real Topology
open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.RadialShell

open private viaEllipse planar_cutoff_shell_polar_identity polar_cutoff_coefficient from
  D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.PolarShell

private theorem weighted_secant_error {w w₀ slope slope₀ ε δ : ℝ}
    (hs : 0 < slope₀) (hs' : slope₀ / 2 ≤ slope)
    (hw : |w - w₀| ≤ ε) (hDiff : |slope - slope₀| ≤ δ) :
    |w / slope - w₀ / slope₀| ≤ (2/slope₀) * ε + (2*|w₀|/slope₀^2) * δ := by
  have hSlope : 0 < slope := (half_pos hs).trans_le hs'
  have hε : 0 ≤ ε := (abs_nonneg _).trans hw
  have hδ : 0 ≤ δ := (abs_nonneg _).trans hDiff
  have hInv : 1 / slope ≤ 2 / slope₀ := by
    rw [div_le_div_iff₀ hSlope hs]
    linarith only [hs']
  have hFirst : |(w-w₀)/slope| ≤ (2/slope₀)*ε := by
    rw [one_div] at hInv
    rw [abs_div,abs_of_pos hSlope, div_eq_mul_inv, mul_comm]
    exact mul_le_mul hInv hw (abs_nonneg _) (by positivity)
  have hSecond : |w₀*(slope₀-slope)/(slope*slope₀)| ≤ (2*|w₀|/slope₀^2)*δ := by
    rw [abs_div,abs_mul,abs_of_pos (mul_pos hSlope hs),abs_sub_comm slope₀ slope]
    calc
      _ = (1/slope) * (|w₀|/slope₀) * |slope-slope₀| := by ring
      _ ≤ (2/slope₀) * (|w₀|/slope₀) * δ :=
        mul_le_mul (mul_le_mul_of_nonneg_right hInv (by positivity)) hDiff (abs_nonneg _) (by positivity)
      _ = _ := by ring
  rw [show w / slope - w₀ / slope₀ = (w-w₀)/slope + w₀*(slope₀-slope)/(slope*slope₀) by
    field_simp; ring]
  exact (abs_add_le ..).trans (add_le_add hFirst hSecond)


open Set MeasureTheory

private theorem interval_band_weight_error {f f' weight : ℝ → ℝ}
    {r₁ r₂ slope₀ w₀ ε δ : ℝ} (hr : r₁ < r₂)
    (hs : 0 < slope₀)
    (hDeriv : ∀ r ∈ Icc r₁ r₂, HasDerivAt f (f' r) r)
    (hSlope : ∀ r ∈ Ioo r₁ r₂, slope₀ / 2 ≤ f' r ∧ |f' r-slope₀| ≤ δ)
    (hCont : ContinuousOn weight (Icc r₁ r₂))
    (hW : ∀ r ∈ Icc r₁ r₂, |weight r-w₀| ≤ ε) :
    |(∫ r in Ico r₁ r₂, weight r) / (f r₂-f r₁) - w₀/slope₀| ≤
      (2/slope₀)*ε + (2*|w₀|/slope₀^2)*δ := by
  let p := r₂-r₁
  have hp : 0 < p := sub_pos.mpr hr
  let v := ∫ r in r₁..r₂, weight r
  have hV : (∫ r in Ico r₁ r₂, weight r) = v := by
    dsimp [v]
    rw [intervalIntegral.integral_of_le hr.le, integral_Ico_eq_integral_Ioc]
  let W := v / p
  have hInt : IntervalIntegrable weight volume r₁ r₂ := hCont.intervalIntegrable_of_Icc hr.le
  have hErrInt : |v-p*w₀| ≤ p*ε := by
    have hi : IntervalIntegrable (fun r => weight r-w₀) volume r₁ r₂ := hInt.sub intervalIntegrable_const
    have hEq : (∫ r in r₁..r₂, weight r-w₀) = v - p*w₀ := by
      rw [intervalIntegral.integral_sub hInt intervalIntegrable_const,intervalIntegral.integral_const,smul_eq_mul]
    rw [← hEq]
    calc
      _ ≤ ∫ r in r₁..r₂, |weight r-w₀| := intervalIntegral.abs_integral_le_integral_abs hr.le
      _ ≤ ∫ _ in r₁..r₂, ε := intervalIntegral.integral_mono_on hr.le hi.abs intervalIntegrable_const hW
      _ = _ := by rw [intervalIntegral.integral_const,smul_eq_mul]
  have hErr : |W-w₀| ≤ ε := by
    rw [show W-w₀ = (v-p*w₀)/p by dsimp [W]; field_simp, abs_div, abs_of_pos hp, div_le_iff₀ hp]
    simpa only [mul_comm] using hErrInt
  have hFC : ContinuousOn f (Icc r₁ r₂) :=
    fun r h => (hDeriv r h).continuousAt.continuousWithinAt
  obtain ⟨c,hc,hRate⟩ := exists_hasDerivAt_eq_slope f f' hr hFC
    (fun r h => hDeriv r (Ioo_subset_Icc_self h))
  obtain ⟨hLower,hSlopeErr⟩ := hSlope c hc
  have hRatio := weighted_secant_error hs hLower hErr hSlopeErr
  rw [hV,show v/(f r₂-f r₁) = W/f' c by rw [hRate]; dsimp [W,p]; field_simp]
  exact hRatio


open private radial_shell_interval from D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.RadialShell
private theorem clipped_interval_band_weight_error
    {f f' weight : ℝ → ℝ}
    {lo hi b₁ b₂ slope₀ w₀ ε δ S Wmax : ℝ}
    (hlo : lo ≤ hi) (hb : b₁ < b₂)
    (hStart : f lo < b₁) (hEnd : b₂ < f hi)
    (hs : 0 < slope₀) (hWmax : 0 ≤ Wmax)
    (hDeriv : ∀ r ∈ Icc lo hi, HasDerivAt f (f' r) r)
    (hSlope : ∀ r ∈ Ioo lo hi, slope₀ / 2 ≤ f' r ∧ |f' r-slope₀| ≤ δ)
    (hCont : ContinuousOn weight (Icc lo hi))
    (hWeight : ∀ r ∈ Icc lo hi, |weight r| ≤ Wmax ∧ |weight r-w₀| ≤ ε) :
    let shell := {r | r ∈ Icc lo hi ∧ b₁ ≤ f r ∧ f r < b₂}
    let A := shell ∩ Iic S
    (|∫ r in A, weight r| / (b₂-b₁) ≤ 2*Wmax/slope₀) ∧
      (shell ⊆ Iic S →
      |(∫ r in A, weight r) / (b₂-b₁) - w₀/slope₀| ≤
      (2/slope₀)*ε + (2*|w₀|/slope₀^2)*δ) := by
  intro shell A
  have hLo := half_pos hs
  have hRate (r) (hr : r ∈ Ioo lo hi) : slope₀/2 ≤ f' r ∧ f' r ≤ slope₀+δ :=
    ⟨(hSlope r hr).1, by have := (abs_le.mp (hSlope r hr).2).2; linarith⟩
  obtain ⟨r₁,r₂,hr₁,hr₂,he₁,he₂,hEq,hWidth,_⟩ :=
    radial_shell_interval hlo hb hStart hEnd hLo hDeriv hRate
  have hMono := strictMonoOn_of_deriv_pos (convex_Icc lo hi)
    (fun r hr => (hDeriv r hr).continuousAt.continuousWithinAt) (by
      rw [interior_Icc]
      intro r hr
      rw [(hDeriv r (Ioo_subset_Icc_self hr)).deriv]
      exact hLo.trans_le (hSlope r hr).1)
  have hr : r₁ < r₂ := (hMono.lt_iff_lt hr₁ hr₂).mp (by rwa [he₁,he₂])
  have hSub : Icc r₁ r₂ ⊆ Icc lo hi := Icc_subset_Icc hr₁.1 hr₂.2
  have hFin : (volume : Measure ℝ) A ≠ ⊤ := by
    apply ne_top_of_le_ne_top (measure_Ico_lt_top : volume (Ico r₁ r₂) < ⊤).ne
    exact measure_mono (show A ⊆ Ico r₁ r₂ from hEq ▸ inter_subset_left)
  have hInt : IntegrableOn weight A := by
    apply ((hCont.mono hSub).integrableOn_compact isCompact_Icc).mono_set
    exact (show A ⊆ Ico r₁ r₂ from hEq ▸ inter_subset_left).trans Ico_subset_Icc_self
  have hB : |∫ r in A, weight r| ≤ Wmax*(r₂-r₁) := by
    let _ : IsFiniteMeasure (volume.restrict A) := isFiniteMeasure_restrict.mpr hFin
    have hAmeas : MeasurableSet A := by
      change MeasurableSet ({r | r ∈ Icc lo hi ∧ b₁ ≤ f r ∧ f r < b₂} ∩ Iic S)
      rw [hEq]
      exact measurableSet_Ico.inter measurableSet_Iic
    have hAE : ∀ᵐ r ∂volume.restrict A, |weight r| ≤ Wmax := by
      filter_upwards [ae_restrict_mem hAmeas] with r hrA
      have hrI : r ∈ Ico r₁ r₂ := hEq ▸ hrA.1
      exact (hWeight r (hSub (Ico_subset_Icc_self hrI))).1
    have hMeasure : volume.real A ≤ r₂-r₁ := by
      have hDom : volume.real A ≤ volume.real (Ico r₁ r₂) :=
        ENNReal.toReal_mono (measure_Ico_lt_top : volume (Ico r₁ r₂) < ⊤).ne
          (measure_mono (show A ⊆ Ico r₁ r₂ from hEq ▸ inter_subset_left))
      rwa [Real.volume_real_Ico_of_le hr.le] at hDom
    calc
      _ ≤ ∫ r in A, |weight r| := abs_integral_le_integral_abs
      _ ≤ ∫ _ in A, Wmax := integral_mono_ae hInt.abs (integrable_const _) hAE
      _ = volume.real A * Wmax := by simp [smul_eq_mul]
      _ ≤ _ := (mul_comm ..).trans_le (mul_le_mul_of_nonneg_left hMeasure hWmax)
  refine ⟨(div_le_iff₀ (sub_pos.mpr hb)).mpr ?_, ?_⟩
  · have hLength : r₂-r₁ ≤ (b₂-b₁)/(slope₀/2) := by rw [le_div_iff₀ hLo, mul_comm]; exact hWidth
    apply hB.trans
    calc
      _ ≤ Wmax*((b₂-b₁)/(slope₀/2)) := mul_le_mul_of_nonneg_left hLength hWmax
      _ = _ := by ring
  · intro hFull
    rw [show A = Ico r₁ r₂ from (inter_eq_left.mpr hFull).trans hEq,←he₁,←he₂]
    exact interval_band_weight_error hr hs (fun r hr => hDeriv r (hSub hr))
      (fun r hr => hSlope r ⟨hr₁.1.trans_lt hr.1,hr.2.trans_le hr₂.2⟩)
      (hCont.mono hSub) (fun r hr => (hWeight r (hSub hr)).2)


open Real


private theorem angular_distance_from_chord {θ θ₀ c : ℝ} (hc : 0 ≤ c)
    (hRange : |θ - θ₀| ≤ π)
    (hChord : (cos θ - cos θ₀)^2 + (sin θ - sin θ₀)^2 ≤ c^2) :
    |θ - θ₀| ≤ π * c / 2 := by
  have hCos := cos_le_one_sub_mul_cos_sq hRange
  have hπ := pi_pos
  have hSquare : (cos θ - cos θ₀)^2 + (sin θ - sin θ₀)^2 =
      2 - 2 * cos (θ - θ₀) := by
    rw [cos_sub]
    nlinarith only [sin_sq_add_cos_sq θ, sin_sq_add_cos_sq θ₀]
  rw [hSquare] at hChord
  have hBound : 2 / π^2 * (θ - θ₀)^2 ≤ c^2 / 2 := by linarith
  have hMul := mul_le_mul_of_nonneg_right hBound (sq_nonneg π)
  have hp2 : π ^ 2 ≠ 0 := pow_ne_zero 2 hπ.ne'
  rw [show 2 / π ^ 2 * (θ - θ₀) ^ 2 * π ^ 2 = 2 * (θ - θ₀)^2 by field_simp] at hMul
  apply le_of_sq_le_sq _ (by positivity)
  rw [sq_abs]
  nlinarith only [hMul]

private theorem chord_near_polar_center_small_arcs {θ φ c : ℝ} (hc : 0 ≤ c)
    (hθ : θ ∈ Icc (-π) π) (hφ : φ ∈ Icc (-π) π)
    (hChord : (cos θ - cos φ)^2 + (sin θ - sin φ)^2 ≤ c^2) :
    let q := π * c / 2
    θ ∈ Icc (φ - q) (φ + q) ∪
      (Icc (φ - 2*π - q) (φ - 2*π + q) ∪ Icc (φ + 2*π - q) (φ + 2*π + q)) := by
  intro q
  rcases le_or_gt (θ-φ) π with hhi | hhi
  · rcases le_or_gt (-π) (θ-φ) with hlo | hlo
    · have hc' := angular_distance_from_chord hc (abs_le.mpr ⟨hlo,hhi⟩) hChord
      exact Or.inl ⟨by have := (abs_le.mp hc').1; dsimp [q]; linarith,
        by have := (abs_le.mp hc').2; dsimp [q]; linarith⟩
    · have hfr : |(θ + 2*π) - φ| ≤ π := abs_le.mpr
        ⟨by linarith only [hθ.1,hφ.2,pi_pos],by linarith only [hlo]⟩
      have hCh : (cos (θ+2*π) - cos φ)^2 + (sin (θ+2*π) - sin φ)^2 ≤ c^2 := by
        simpa using hChord
      have hDist := abs_le.mp (angular_distance_from_chord hc hfr hCh)
      exact Or.inr (Or.inl ⟨by dsimp [q]; linarith only [hDist.1],
        by dsimp [q]; linarith only [hDist.2]⟩)
  · have hfr : |(θ - 2*π) - φ| ≤ π := abs_le.mpr
      ⟨by linarith only [hhi],by linarith only [hθ.2,hφ.1,pi_pos]⟩
    have hCh : (cos (θ-2*π) - cos φ)^2 + (sin (θ-2*π) - sin φ)^2 ≤ c^2 := by
      simpa using hChord
    have hDist := abs_le.mp (angular_distance_from_chord hc hfr hCh)
    exact Or.inr (Or.inr ⟨by dsimp [q]; linarith only [hDist.1],
      by dsimp [q]; linarith only [hDist.2]⟩)



private theorem volume_chord_near_polar_center {φ c : ℝ} (hc : 0 ≤ c)
    (hφ : φ ∈ Icc (-π) π) :
    (volume : Measure ℝ) {θ | θ ∈ Icc (-π) π ∧
      (cos θ - cos φ)^2 + (sin θ - sin φ)^2 ≤ c^2} ≤ ENNReal.ofReal (3*π*c) := by
  let T := {θ | θ ∈ Icc (-π) π ∧
    (cos θ - cos φ)^2 + (sin θ - sin φ)^2 ≤ c^2}
  let q := π*c/2
  let A := Icc (φ-q) (φ+q)
  let B := Icc (φ-2*π-q) (φ-2*π+q)
  let C := Icc (φ+2*π-q) (φ+2*π+q)
  have hT : T ⊆ A ∪ (B ∪ C) := fun _ h => chord_near_polar_center_small_arcs hc h.1 hφ h.2
  have hAC : volume A = ENNReal.ofReal (π*c) := by
    dsimp [A,q]
    rw [Real.volume_Icc]
    congr 1
    ring
  have hBC : volume B = ENNReal.ofReal (π*c) := by
    dsimp [B,q]
    rw [Real.volume_Icc]
    congr 1
    ring
  have hCC : volume C = ENNReal.ofReal (π*c) := by
    dsimp [C,q]
    rw [Real.volume_Icc]
    congr 1
    ring
  calc
    volume T ≤ volume (A ∪ (B ∪ C)) := measure_mono hT
    _ ≤ volume A + volume (B ∪ C) := measure_union_le A (B ∪ C)
    _ ≤ volume A + (volume B + volume C) :=
      add_le_add_right (measure_union_le B C) (volume A)
    _ = ENNReal.ofReal (3*π*c) := by
      rw [hAC,hBC,hCC,← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_add (by positivity) (by positivity)]
      congr 1
      ring



private theorem chord_bound_from_polar_distance {r s a b θ φ : ℝ}
    (ha : 0 < a) (hr : a ≤ r) (hs : a ≤ s)
    (hdist : (r * cos θ - s * cos φ)^2 + (r * sin θ - s * sin φ)^2 ≤ b^2) :
    (cos θ - cos φ)^2 + (sin θ - sin φ)^2 ≤ (b / a)^2 := by
  let c := (cos θ - cos φ)^2 + (sin θ - sin φ)^2
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hIdentity : (r * cos θ - s * cos φ)^2 + (r * sin θ - s * sin φ)^2 =
      (r-s)^2 + r*s*c := by
    dsimp [c]
    linear_combination (r^2 - r*s) * (sin_sq_add_cos_sq θ) +
      (s^2 - r*s) * (sin_sq_add_cos_sq φ)
  rw [hIdentity] at hdist
  have ha2 : a^2 ≤ r*s := by
    rw [pow_two]
    exact mul_le_mul hr hs ha.le (ha.le.trans hr)
  have hcd := mul_le_mul_of_nonneg_right ha2 hc
  change c ≤ (b/a)^2
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos ha)]
  nlinarith only [hcd,hdist,sq_nonneg (r-s)]

private theorem polar_face_radius {H D cap r θ : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hCap : 0 < cap) (hr : 0 ≤ r)
    (hOutside : cap < r * (cos θ / √H - sin θ / √D)) :
    let a := H * D / (H + D)
    let q := cos θ / √H - sin θ / √D
    let rFace := cap / q
    0 < q ∧ cap * √a ≤ rFace ∧ rFace < r ∧ rFace * q = cap := by
  intro a q rFace
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : (√a / √H)^2 + (√a / √D)^2 = 1 := by
    rw [div_pow,div_pow,sq_sqrt ha.le,sq_sqrt hH.le,sq_sqrt hD.le]
    dsimp [a]
    field_simp
    ring
  have hQ : 0 < q := pos_of_mul_pos_right (hCap.trans hOutside) hr
  have hModel : √a * q ≤ 1 := by
    dsimp [q]
    have hTrig := sin_sq_add_cos_sq θ
    nlinarith only [hA,hTrig,sq_nonneg (cos θ - √a/√H),sq_nonneg (sin θ + √a/√D),
      show √a * (cos θ / √H - sin θ / √D) =
        cos θ * (√a/√H) - sin θ * (√a/√D) by ring]
  refine ⟨hQ, (le_div_iff₀ hQ).mpr ?_, (div_lt_iff₀ hQ).mpr hOutside, div_mul_cancel₀ _ hQ.ne'⟩
  convert mul_le_mul_of_nonneg_left hModel hCap.le using 1 <;> ring


private theorem measure_face_clipped_angles
    {H D d x₁ x₂ m t ε u₀ Rm φ : ℝ} {A : Set ℝ}
    (hH : 0 < H) (hD : 0 < D) (hd : 0 < d)
    (hu₀ : 0 < u₀) (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (hCap : 0 < (x₂-x₁)/d) (hTrans : u₀ ≤ ((x₂-x₁)/d) * √(H*D/(H+D)))
    (hRm : u₀ ≤ Rm) (hφ : φ ∈ Icc (-π) π)
    (hm₁ : √H * ((m-x₁)/d) = Rm * cos φ)
    (hm₂ : √D * ((m-x₂)/d) = Rm * sin φ)
    (hClip : ∀ θ ∈ A, θ ∈ Icc (-π) π ∧ ∃ r ≥ 0,
      let n := cos θ/√H - sin θ/√D
      let s := ((x₂-x₁)/d)/n
      (x₂-x₁)/d < r*n ∧ |(x₁+d*(s*cos θ/√H)-m)/d| ≤ ε * t) :
    (volume : Measure ℝ) A ≤ ENNReal.ofReal (3*π*(√(H+D)*ε/u₀)*t) := by
  have hH0 := sqrt_pos.mpr hH
  have hD0 := sqrt_pos.mpr hD
  have hHD0 := sqrt_pos.mpr (add_pos hH hD)
  let b := √(H+D) * ε * t
  have hb : 0 ≤ b := by dsimp [b]; positivity
  let K := {θ | θ ∈ Icc (-π) π ∧
    (cos θ - cos φ)^2 + (sin θ - sin φ)^2 ≤ (b/u₀)^2}
  have hSub : A ⊆ K := by
    intro θ hθ
    obtain ⟨hθI,r,hr,hrOut,hrGap⟩ := hClip θ hθ
    let n := cos θ/√H - sin θ/√D
    let s := ((x₂-x₁)/d)/n
    have h := polar_face_radius hH hD hCap hr hrOut
    change 0 < n ∧ (x₂-x₁)/d * √(H*D/(H+D)) ≤ s ∧ s < r ∧ s*n = (x₂-x₁)/d at h
    have hs₀ : u₀ ≤ s := hTrans.trans h.2.1
    let z := x₁+d*(s*cos θ/√H)
    have hz : z = x₂+d*(s*sin θ/√D) := by
      have h' := congrArg (fun v : ℝ => d*v) h.2.2.2
      have hEq : d * (s*n) = x₂-x₁ := by
        refine h'.trans ?_
        field_simp
      dsimp only [n] at hEq
      dsimp only [z]
      ring_nf at hEq ⊢
      linarith only [hEq]
    have hl : s*cos θ - Rm*cos φ = √H * ((z-m)/d) := by
      rw [←hm₁]
      dsimp [z]
      field_simp
      ring
    have hh : s*sin θ - Rm*sin φ = √D * ((z-m)/d) := by
      rw [←hm₂, hz]
      field_simp
      ring
    have hBound : ((z-m)/d)^2 ≤ (ε*t)^2 := by
      calc
        _ = |(z-m)/d|^2 := (sq_abs _).symm
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hrGap 2
    have hEuclidean : (s*cos θ-Rm*cos φ)^2 + (s*sin θ-Rm*sin φ)^2 ≤ b^2 := by
      rw [hl,hh,mul_pow,mul_pow,sq_sqrt hH.le,sq_sqrt hD.le]
      rw [←add_mul,show b^2 = (H+D)*(ε*t)^2 by dsimp [b]; rw [mul_assoc,mul_pow,sq_sqrt (add_nonneg hH.le hD.le)]]
      exact mul_le_mul_of_nonneg_left hBound (add_nonneg hH.le hD.le)
    exact ⟨hθI, chord_bound_from_polar_distance hu₀ hs₀ hRm hEuclidean⟩
  refine (measure_mono hSub).trans ((volume_chord_near_polar_center (div_nonneg hb hu₀.le) hφ).trans_eq ?_)
  congr 1
  dsimp [b]
  ring


private theorem polar_coordinates_of_affine_face {H D X Y cap : ℝ} (hH : 0 < H)
    (hD : 0 < D) (hCap : 0 < cap) (hDiff : X-Y = cap) :
    let a := H*D/(H+D)
    ∃ r θ : ℝ, cap * √a ≤ r ∧ θ ∈ Icc (-π) π ∧
      √H*X = r*cos θ ∧ √D*Y = r*sin θ := by
  intro a
  let z : ℂ := ⟨√H*X,√D*Y⟩
  have hH' := sqrt_pos.mpr hH
  have hD' := sqrt_pos.mpr hD
  have hz : z ≠ 0 := by
    intro hz
    have hX : √H*X = 0 := congrArg Complex.re hz
    have hY : √D*Y = 0 := congrArg Complex.im hz
    have hX₀ := (mul_eq_zero.mp hX).resolve_left hH'.ne'
    have hY₀ := (mul_eq_zero.mp hY).resolve_left hD'.ne'
    linarith
  let r := ‖z‖
  let θ := z.arg
  have hr : 0 < r := norm_pos_iff.mpr hz
  have hCos : √H*X = r*cos θ := by
    rw [show cos θ = (√H*X)/r from Complex.cos_arg hz]
    field_simp
  have hSin : √D*Y = r*sin θ := by
    rw [show sin θ = (√D*Y)/r from Complex.sin_arg z]
    field_simp
  have ha : 0 < a := by dsimp [a]; positivity
  have hA : (√a / √H)^2 + (√a / √D)^2 = 1 := by
    rw [div_pow,div_pow,sq_sqrt ha.le,sq_sqrt hH.le,sq_sqrt hD.le]
    dsimp [a]
    field_simp
    ring
  have hC : √a * (cos θ / √H - sin θ / √D) ≤ 1 := by
    nlinarith only [hA,sin_sq_add_cos_sq θ,sq_nonneg (cos θ - √a/√H),
      sq_nonneg (sin θ + √a/√D),show √a*(cos θ/√H-sin θ/√D) =
        cos θ*(√a/√H)-sin θ*(√a/√D) by ring]
  have hExact : r * (cos θ / √H - sin θ / √D) = cap := by
    rw [mul_sub,← mul_div_assoc,← mul_div_assoc,←hCos,←hSin]
    rw [mul_comm (√H) X, mul_comm (√D) Y, mul_div_cancel_right₀ _ hH'.ne',
      mul_div_cancel_right₀ _ hD'.ne']
    exact hDiff
  have hRad : cap * √a ≤ r := by
    have h := mul_le_mul_of_nonneg_left hC hr.le
    rwa [show r*(√a*(cos θ/√H-sin θ/√D)) = (r*(cos θ/√H-sin θ/√D))*√a by ring,
      hExact,mul_one] at h
  exact ⟨r,θ,hRad,Ioc_subset_Icc_self (Complex.arg_mem_Ioc z),hCos,hSin⟩

private theorem discarded_ray_face_distance {F : ℝ → ℝ} {q m d t B J κ rFace r : ℝ}
    (hT : 0 < t) (hκ : 0 < κ) (hBJ : 0 ≤ B + J)
    (hMonotone : MonotoneOn F (Icc rFace r)) (hFace : rFace ≤ r)
    (hGap : κ * ((q - m) / d)^2 ≤ F rFace + J * t^2)
    (hLevel : F r ≤ B * t^2) :
    |(q - m) / d| ≤ √((B + J) / κ) * t := by
  have hF := hMonotone (left_mem_Icc.mpr hFace) (right_mem_Icc.mpr hFace) hFace
  have hLe : ((q - m) / d)^2 ≤ ((B + J) / κ) * t^2 := by
    rw [show (B + J) / κ * t^2 = ((B + J) * t^2) / κ by ring, le_div_iff₀ hκ]
    nlinarith only [hGap, hLevel, hF]
  apply le_of_sq_le_sq _ (by positivity)
  rwa [sq_abs, mul_pow, Real.sq_sqrt (div_nonneg hBJ hκ.le)]


private theorem measure_angles_of_discarded_band
    {H D d x₁ x₂ m t B J κ rMin rMax : ℝ} {A : Set ℝ}
    (hH : 0 < H) (hD : 0 < D) (hd : 0 < d)
    (hMin : 0 < rMin) (hκ : 0 < κ) (hBJ : 0 ≤ B + J) (ht : 0 < t)
    (hCap : 0 < (x₂-x₁)/d) (hTrans : rMin ≤ ((x₂-x₁)/d) * √(H*D/(H+D)))
    (f : ℝ → ℝ → ℝ → ℝ)
    (hMono : ∀ θ ∈ Icc (-π) π, ∀ u ∈ Icc (0:ℝ) 1, MonotoneOn (f θ u) (Icc rMin rMax))
    (hFace : ∀ θ ∈ Icc (-π) π, ∀ u ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc rMin rMax,
      s*(cos θ/√H - sin θ/√D) = (x₂-x₁)/d →
      κ * ((x₁+d*(s*cos θ/√H)-m)/d)^2 ≤ f θ u s + J*t^2)
    (hOutside : ∀ θ ∈ A, θ ∈ Icc (-π) π ∧ ∃ u ∈ Icc (0:ℝ) 1, ∃ r ∈ Icc rMin rMax,
      (x₂-x₁)/d < r*(cos θ/√H - sin θ/√D) ∧ f θ u r ≤ B*t^2) :
    (volume : Measure ℝ) A ≤ ENNReal.ofReal
      (3*π*(√(H+D)*√((B+J)/κ)/rMin)*t) := by
  have hDist : (m-x₁)/d - (m-x₂)/d = (x₂-x₁)/d := by ring
  obtain ⟨Rm,φ,hRm,hφ,hm₁,hm₂⟩ := polar_coordinates_of_affine_face hH hD hCap hDist
  refine measure_face_clipped_angles hH hD hd hMin (sqrt_nonneg _) ht.le hCap
    hTrans (hTrans.trans hRm) hφ hm₁ hm₂ ?_
  intro θ hθ
  obtain ⟨hθI,u,hu,r,hr,hOut,hLevel⟩ := hOutside θ hθ
  have hr₀ : 0 ≤ r := hMin.le.trans hr.1
  obtain ⟨_,hS,hsr,heq⟩ := polar_face_radius hH hD hCap hr₀ hOut
  let s := ((x₂-x₁)/d)/(cos θ/√H - sin θ/√D)
  have hsI : s ∈ Icc rMin rMax := ⟨hTrans.trans hS, hsr.le.trans hr.2⟩
  have hMono' : MonotoneOn (f θ u) (Icc s r) :=
    (hMono θ hθI u hu).mono (Icc_subset_Icc hsI.1 hr.2)
  refine ⟨hθI,r,hr₀,hOut,?_⟩
  exact discarded_ray_face_distance ht hκ hBJ hMono' hsr.le (hFace θ hθI u hu s hsI heq) hLevel


private theorem integrate_error_with_exception {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {g f : X → ℝ} {S : Set X} {ε M : ℝ}
    (hS : MeasurableSet S) (hg : Integrable g μ) (hf : Integrable f μ)
    (hbound : ∀ᵐ x ∂μ, |g x-f x| ≤ ε + S.indicator (fun _ => M) x) :
    |(∫ x, g x ∂μ) - (∫ x, f x ∂μ)| ≤ ε*μ.real univ + M*μ.real S := by
  rw [← integral_sub hg hf]
  have hi : Integrable (S.indicator (fun _ => M)) μ := (integrable_const M).indicator hS
  calc
    _ ≤ ∫ x, |g x - f x| ∂μ := abs_integral_le_integral_abs
    _ ≤ ∫ x, ε + S.indicator (fun _ => M) x ∂μ :=
      integral_mono_ae (hg.sub hf).abs ((integrable_const ε).add hi) hbound
    _ = _ := by
      rw [integral_add (integrable_const ε) hi,MeasureTheory.integral_indicator hS,MeasureTheory.integral_const, setIntegral_const,
        smul_eq_mul,smul_eq_mul,mul_comm (μ.real univ),mul_comm (μ.real S)]


private theorem integrate_angular_exception {g f : ℝ × ℝ → ℝ}
    {B : Set ℝ} {ε M b : ℝ}
    (hB : MeasurableSet B) (hb : 0 ≤ b) (hM : 0 ≤ M)
    (hLength : (volume : Measure ℝ) B ≤ ENNReal.ofReal b) :
    let angles := Ioo (-Real.pi) Real.pi
    let samples := Icc (0:ℝ) 1
    let μ := (volume : Measure ℝ).restrict angles
    let ν := (volume : Measure ℝ).restrict samples
    Integrable g (μ.prod ν) → Integrable f (μ.prod ν) →
    (∀ z ∈ angles ×ˢ samples,
      |g z-f z| ≤ ε + (B ×ˢ (univ : Set ℝ)).indicator (fun _ => M) z) →
    |(∫ z, g z ∂μ.prod ν) - (∫ z, f z ∂μ.prod ν)| ≤ ε*(2*Real.pi) + M*b := by
  intro angles samples μ ν hg hf hBound
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono Ioo_subset_Icc_self))
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hν : ν univ = 1 := by simp [ν, samples]
  have hνR : ν.real univ = 1 := by simp [Measure.real,hν]
  have hμ : μ.real univ = 2*Real.pi := by
    rw [Measure.real,show μ univ = volume angles by simp [μ]]
    dsimp [angles]
    rw [Real.volume_Ioo,ENNReal.toReal_ofReal (by linarith only [Real.pi_pos])]
    ring
  have hAE : ∀ᵐ z ∂μ.prod ν, z ∈ angles ×ˢ samples :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Icc)).mpr
      ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ =>
        (ae_restrict_mem measurableSet_Icc).mono fun u hu => ⟨hθ,hu⟩)
  have h := integrate_error_with_exception (hB.prod MeasurableSet.univ) hg hf
    (hAE.mono hBound)
  have hProd (T : Set ℝ) : (μ.prod ν).real (T ×ˢ (univ : Set ℝ)) = μ.real T := by
    simp only [Measure.real, Measure.prod_prod, hν, mul_one]
  rw [← Set.univ_prod_univ, hProd, hProd, hμ] at h
  have hB' : μ.real B ≤ b := by
    have hμB : μ B ≤ volume B := Measure.le_iff.mp (Measure.restrict_le_self (s := angles)) B hB
    have hh := hμB.trans hLength
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq
      (ENNReal.toReal_ofReal hb)
  exact h.trans (add_le_add_right (mul_le_mul_of_nonneg_left hB' hM) _)



private theorem clipped_elliptic_band_quantitative
    {H D d x₁ x₂ m t B J κ rMin R lo hi b₁ b₂ slope₀ Wmax ε δ K : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hd : 0 < d)
    (hMin : 0 < rMin) (hκ : 0 < κ) (hBJ : 0 ≤ B + J) (ht : 0 < t)
    (hCap : 0 < (x₂-x₁)/d) (hTrans : rMin ≤ ((x₂-x₁)/d) * √(H*D/(H+D)))
    (hlo : lo ≤ hi) (hLoMin : rMin ≤ lo) (hHiMax : hi ≤ R)
    (hb : b₁ < b₂) (hUpper : b₂ ≤ B*t^2) (hs : 0 < slope₀) (hWmax : 0 ≤ Wmax)
    (hε : 0 ≤ ε) (hδ : 0 ≤ δ) (hK : 0 ≤ K)
    (f f' weight : ℝ → ℝ → ℝ → ℝ) (model : ℝ → ℝ)
    (hMono : ∀ θ ∈ Icc (-π) π, ∀ u ∈ Icc (0:ℝ) 1, MonotoneOn (f θ u) (Icc rMin R))
    (hFace : ∀ θ ∈ Icc (-π) π, ∀ u ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc rMin R,
      s*(cos θ/√H - sin θ/√D) = (x₂-x₁)/d →
      κ * ((x₁+d*(s*cos θ/√H)-m)/d)^2 ≤ f θ u s + J*t^2) :
    let angles := Ioo (-π) π
    let samples := Icc (0:ℝ) 1
    let μ := (volume : Measure ℝ).restrict angles
    let ν := (volume : Measure ℝ).restrict samples
    let band (θ u : ℝ) := {r | r ∈ Icc lo hi ∧ b₁ ≤ f θ u r ∧ f θ u r < b₂}
    let clip (θ : ℝ) := {r | r*(cos θ/√H - sin θ/√D) ≤ (x₂-x₁)/d}
    let mass (z : ℝ × ℝ) :=
      (∫ r in band z.1 z.2 ∩ clip z.1, weight z.1 z.2 r) / (b₂-b₁)
    let density (z : ℝ × ℝ) := model z.1/slope₀
    Integrable mass (μ.prod ν) → Integrable density (μ.prod ν) →
    (∀ z ∈ angles ×ˢ samples,
      f z.1 z.2 lo < b₁ ∧ b₂ < f z.1 z.2 hi ∧ |model z.1| ≤ K ∧
      (∀ r ∈ Icc lo hi, HasDerivAt (f z.1 z.2) (f' z.1 z.2 r) r) ∧
      (∀ r ∈ Ioo lo hi, slope₀/2 ≤ f' z.1 z.2 r ∧ |f' z.1 z.2 r-slope₀| ≤ δ) ∧
      ContinuousOn (weight z.1 z.2) (Icc lo hi) ∧
      ∀ r ∈ Icc lo hi, |weight z.1 z.2 r| ≤ Wmax ∧ |weight z.1 z.2 r-model z.1| ≤ ε) →
    |(∫ z, mass z ∂μ.prod ν) - (∫ z, density z ∂μ.prod ν)| ≤
      ((2/slope₀)*ε + (2*K/slope₀^2)*δ)*(2*π) +
      ((2*Wmax+K)/slope₀)*(3*π*(√(H+D)*√((B+J)/κ)/rMin)*t) := by
  intro angles samples μ ν band clip mass density hMass hDensity hData
  let A := {θ ∈ angles | ∃ u ∈ samples, ∃ r ∈ band θ u, r ∉ clip θ}
  let E := toMeasurable (volume : Measure ℝ) A
  let L := 3*π*(√(H+D)*√((B+J)/κ)/rMin)*t
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hLength : (volume : Measure ℝ) E ≤ ENNReal.ofReal L := by
    rw [measure_toMeasurable]
    apply measure_angles_of_discarded_band hH hD hd hMin hκ hBJ ht hCap hTrans f hMono hFace
    rintro θ ⟨hθ, u, hu, r, hr, hOut⟩
    refine ⟨Ioo_subset_Icc_self hθ,u,hu,r,⟨hLoMin.trans hr.1.1,hr.1.2.trans hHiMax⟩,lt_of_not_ge hOut,hr.2.2.le.trans hUpper⟩
  apply integrate_angular_exception (measurableSet_toMeasurable _ _) hL (by positivity) hLength hMass hDensity
  intro z hz
  obtain ⟨hStart,hEnd,hModel,hDiff,hSlope,hCont,hWeight⟩ := hData z hz
  have hAbs : |model z.1/slope₀| ≤ K/slope₀ := by rw [abs_div,abs_of_pos hs]; gcongr
  let v := cos z.1/√H - sin z.1/√D
  let p := (x₂-x₁)/d
  have hp : 0 < p := hCap
  let S := if 0 < v then p/v else hi
  have hSet : band z.1 z.2 ∩ clip z.1 = band z.1 z.2 ∩ Iic S := by
    ext r
    change (_ ∧ r*v ≤ p) ↔ (_ ∧ r ≤ S)
    apply and_congr_right
    intro hr
    by_cases hv : 0 < v
    · simp only [S,ite_eq_left hv,le_div_iff₀ hv]
    · have hr₀ : 0 ≤ r := hMin.le.trans (hLoMin.trans hr.1.1)
      have hTrue : r*v ≤ p := (mul_nonpos_of_nonneg_of_nonpos hr₀ (le_of_not_gt hv)).trans hp.le
      simp [S,hv,hTrue,hr.1.2]
  have hComp := clipped_interval_band_weight_error hlo hb hStart hEnd hs hWmax hDiff hSlope hCont hWeight (S := S)
  change (|∫ r in band z.1 z.2 ∩ Iic S, weight z.1 z.2 r|/(b₂-b₁) ≤ 2*Wmax/slope₀) ∧
      (band z.1 z.2 ⊆ Iic S →
        |(∫ r in band z.1 z.2 ∩ Iic S, weight z.1 z.2 r)/(b₂-b₁) - model z.1/slope₀| ≤
          (2/slope₀)*ε + (2*|model z.1|/slope₀^2)*δ) at hComp
  by_cases hZE : z.1 ∈ E
  · rw [indicator_of_mem (show z ∈ E ×ˢ (univ : Set ℝ) from ⟨hZE,trivial⟩)]
    have hm : |mass z| ≤ 2*Wmax/slope₀ := by
      dsimp [mass]
      rw [hSet,abs_div,abs_of_pos (sub_pos.mpr hb)]
      exact hComp.1
    have h0 : 0 ≤ (2/slope₀)*ε + (2*K/slope₀^2)*δ := by positivity
    have hAll := (abs_sub _ _).trans (add_le_add hm hAbs)
    change |mass z - model z.1/slope₀| ≤ _
    rw [← add_div] at hAll
    exact hAll.trans (le_add_of_nonneg_left h0)
  · rw [indicator_of_notMem (show z ∉ E ×ˢ (univ : Set ℝ) from fun h => hZE h.1),add_zero]
    have hFull : band z.1 z.2 ⊆ clip z.1 := by
      intro r hr
      by_contra! hout
      exact hZE (subset_toMeasurable _ _ ⟨hz.1,z.2,hz.2,r,hr,hout⟩)
    have hS : band z.1 z.2 ⊆ Iic S := fun r hr =>
      (show r ∈ band z.1 z.2 ∩ Iic S from hSet ▸ ⟨hr,hFull hr⟩).2
    change |(∫ r in band z.1 z.2 ∩ clip z.1, weight z.1 z.2 r)/(b₂-b₁) - model z.1/slope₀| ≤ _
    rw [hSet]
    apply (hComp.2 hS).trans
    gcongr


open Real Set

open private radial_shell_quadratic_bracket from D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.RadialShell

private theorem uniform_quadratic_band_bracket {Z : Type*} (f : Z → ℝ → ℝ)
    {a R e U b₁ b₂ : ℝ} (hR : 0 ≤ R) (he : 0 < e) (hU : 0 ≤ U)
    (hPositive : 0 < a - (2*U+1)*e) (hFit : a+(2*U+1)*e ≤ R^2)
    (hb : b₁ < b₂) (hb₁ : |b₁-a| ≤ U*e) (hb₂ : |b₂-a| ≤ U*e)
    (hData : ∀ z r, r ∈ Icc 0 R → |f z r-r^2| ≤ U*e) :
    let error := max |b₁-a| |b₂-a| + U*e + e
    let lo := √(a-error)
    let hi := √(a+error)
    lo ≤ hi ∧ Icc lo hi ⊆ Icc 0 R ∧
    (∀ r ∈ Icc lo hi, |r^2-a| ≤ (2*U+1)*e ∧ |r-√a| ≤ ((2*U+1)/√a)*e) ∧
    ∀ z, f z lo < b₁ ∧ b₂ < f z hi ∧
      {r | r ∈ Icc 0 R ∧ b₁ ≤ f z r ∧ f z r < b₂} =
      {r | r ∈ Icc lo hi ∧ b₁ ≤ f z r ∧ f z r < b₂} := by
  intro error lo hi
  have hUpper : error ≤ (2*U+1)*e := by
    dsimp [error]
    linarith only [max_le hb₁ hb₂]
  have hNonneg : 0 ≤ error := by
    dsimp [error]
    exact add_nonneg (add_nonneg ((abs_nonneg _).trans (le_max_left ..)) (mul_nonneg hU he.le)) he.le
  have hPos : 0 < a-error := by linarith only [hPositive,hUpper]
  have ha : 0 < a := by linarith only [hPos,hNonneg]
  have hMax : a+error ≤ R^2 := by linarith only [hFit,hUpper]
  have hloSq : lo^2 = a-error := sq_sqrt hPos.le
  have hhiSq : hi^2 = a+error := sq_sqrt (add_nonneg ha.le hNonneg)
  have hlo : 0 ≤ lo := sqrt_nonneg _
  have hLoHi : lo ≤ hi := sqrt_le_sqrt (by linarith only [hNonneg])
  refine ⟨hLoHi,Icc_subset_Icc hlo (le_of_sq_le_sq (hhiSq.trans_le hMax) hR),?_,?_⟩
  · intro r hr
    have hrPos := hlo.trans hr.1
    have hLow := pow_le_pow_left₀ hlo hr.1 2
    have hHigh := pow_le_pow_left₀ hrPos hr.2 2
    rw [hloSq] at hLow
    rw [hhiSq] at hHigh
    have hSq : |r^2-a| ≤ (2*U+1)*e := abs_le.mpr
      ⟨by linarith only [hLow,hUpper],by linarith only [hHigh,hUpper]⟩
    refine ⟨hSq,?_⟩
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sqrt_pos.mpr ha)).mpr
    calc
      |r-√a| * √a ≤ |r-√a| * (r+√a) :=
        mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hrPos) (abs_nonneg _)
      _ = |r^2-a| := by
        rw [←abs_of_nonneg (add_nonneg hrPos (sqrt_nonneg a)),←abs_mul]
        rw [show (r-√a)*(r+√a)=r^2-a by nlinarith only [sq_sqrt ha.le]]
      _ ≤ _ := hSq
  · intro z
    exact (radial_shell_quadratic_bracket hR hb.le (mul_nonneg hU he.le) he
      (hData z) hPos hMax).2



private theorem elliptic_band_rate_from_uniform_data
    {H D d x₁ x₂ m t U e J B κ R b₁ b₂ p Wmax K : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hd : 0 < d)
    (ht : 0 < t) (hte : t ≤ e) (hκ : 0 < κ) (hBJ : 0 ≤ B+J)
    (hCap : 1/2 ≤ (x₂-x₁)/d) (hU : 0 ≤ U) (hK : 0 ≤ K) (hWmax : 0 ≤ Wmax)
    (hb : b₁ < b₂) (hUpper : b₂-p ≤ B*t^2)
    (f f' weight : ℝ × ℝ → ℝ → ℝ) (model : ℝ → ℝ) :
    let a := H*D/(H+D)
    let r₀ := √a
    let angles := Ioo (-π) π
    let samples := Icc (0:ℝ) 1
    let μ := (volume : Measure ℝ).restrict angles
    let ν := (volume : Measure ℝ).restrict samples
    let shell (z : ℝ × ℝ) := {r | r ∈ Icc 0 R ∧ b₁ ≤ f z r ∧ f z r < b₂} ∩
      {r | r*(cos z.1/√H-sin z.1/√D) ≤ (x₂-x₁)/d}
    let mass (z : ℝ × ℝ) := (∫ r in shell z, weight z r)/(b₂-b₁)
    let density (z : ℝ × ℝ) := model z.1*a/(2*r₀)
    √a < R → (2*U+1)*e ≤ a/4 → U*e ≤ r₀/2 → a+(2*U+1)*e ≤ R^2 →
    |b₁-a| ≤ U*e → |b₂-a| ≤ U*e →
    Integrable mass (μ.prod ν) → Integrable density (μ.prod ν) →
    (∀ z ∈ Icc (-π) π ×ˢ samples,
      |model z.1| ≤ K ∧ ContinuousOn (weight z) (Icc 0 R) ∧
      (∀ r ∈ Icc 0 R, |f z r-r^2| ≤ U*e ∧ HasDerivAt (f z) (f' z r) r ∧
        |f' z r-2*r| ≤ U*e ∧ |weight z r-model z.1*r^2| ≤ U*e ∧ |weight z r| ≤ Wmax) ∧
      ∀ s ∈ Icc (r₀/2) R, s*(cos z.1/√H-sin z.1/√D) = (x₂-x₁)/d →
        κ*((x₁+d*(s*cos z.1/√H)-m)/d)^2 ≤ f z s - p + J*t^2) →
    |(∫ z, mass z ∂μ.prod ν) - (∫ z, density z ∂μ.prod ν)| ≤
      (((2/(2*r₀))*(U+K*(2*U+1)) +
        (2*(K*a)/(2*r₀)^2)*(U+2*((2*U+1)/r₀)))*(2*π) +
        ((2*Wmax+K*a)/(2*r₀))*(3*π*(√(H+D)*√((B+J)/κ)/(r₀/2))))*e := by
  intro a r₀ angles samples μ ν shell mass density hR hSmall hSlopeSmall hFit hb₁ hb₂ hMass hDensity hData
  have ha : 0 < a := by dsimp [a]; positivity
  have hr₀ : 0 < r₀ := sqrt_pos.mpr ha
  have hR₀ : 0 ≤ R := hr₀.le.trans hR.le
  have he := ht.trans_le hte
  have hPositive : 0 < a-(2*U+1)*e := by linarith only [ha,hSmall]
  let Z := {z : ℝ × ℝ // z ∈ Icc (-π) π ×ˢ samples}
  let err := max |b₁-a| |b₂-a| + U*e + e
  let lo := √(a-err)
  let hi := √(a+err)
  have hErr : err ≤ (2*U+1)*e := by dsimp [err]; linarith only [max_le hb₁ hb₂]
  have hBracket := uniform_quadratic_band_bracket (fun z : Z => f z.1)
    hR₀ he hU hPositive hFit hb hb₁ hb₂ (fun z r hr => ((hData z.1 z.2).2.2.1 r hr).1)
  obtain ⟨hLoHi,hSub,hRad,hCover⟩ := hBracket
  have hLo : 3*r₀/4 ≤ lo := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [show lo^2 = a-err from sq_sqrt (by linarith only [ha,hSmall,hErr])]
    have hSq : r₀^2 = a := sq_sqrt ha.le
    nlinarith only [hSq,hSmall,hErr,ha]
  have hL : r₀/2 ≤ lo := (by linarith only [hr₀] : r₀/2 ≤ 3*r₀/4).trans hLo
  have hHi : hi ≤ R := (hSub (right_mem_Icc.mpr hLoHi)).2
  have hCapPos : 0 < (x₂-x₁)/d := (by norm_num : (0:ℝ) < 1/2).trans_le hCap
  have hCapLow : r₀/2 ≤ ((x₂-x₁)/d)*√(H*D/(H+D)) := by
    change r₀/2 ≤ ((x₂-x₁)/d)*r₀
    linarith only [mul_le_mul_of_nonneg_right hCap hr₀.le]
  let g (θ u r : ℝ) := f (θ,u) r-p
  let ε := (U+K*(2*U+1))*e
  let δ := (U+2*((2*U+1)/r₀))*e
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hδ : 0 ≤ δ := by dsimp [δ]; positivity
  have hCompare := clipped_elliptic_band_quantitative hH hD hd (half_pos hr₀) hκ hBJ ht
    hCapPos hCapLow hLoHi hL hHi (show b₁-p < b₂-p by linarith only [hb])
    hUpper (show 0 < 2*r₀ by positivity) hWmax hε hδ (mul_nonneg hK ha.le)
    (m := m) (f := g) (f' := fun θ u r => f' (θ,u) r) (weight := fun θ u r => weight (θ,u) r)
    (model := fun θ => model θ*a)
  have hMono : ∀ θ ∈ Icc (-π) π, ∀ u ∈ Icc (0:ℝ) 1, MonotoneOn (g θ u) (Icc (r₀/2) R) := by
    intro θ hθ u hu
    apply (strictMonoOn_of_deriv_pos (convex_Icc ..) ?_ ?_).monotoneOn
    · intro r hr
      have h := ((hData (θ,u) ⟨hθ,hu⟩).2.2.1 r ⟨(half_pos hr₀).le.trans hr.1,hr.2⟩).2.1
      exact (h.sub_const p).continuousAt.continuousWithinAt
    rw [interior_Icc]
    intro r hr
    have h := ((hData (θ,u) ⟨hθ,hu⟩).2.2.1 r ⟨(half_pos hr₀).le.trans hr.1.le,hr.2.le⟩).2
    rw [(h.1.sub_const p).deriv]
    linarith only [hr.1,hSlopeSmall,(abs_le.mp h.2.1).1,hr₀]
  have hDiv : b₂-p-(b₁-p) = b₂-b₁ := by ring
  have hBand (z : ℝ × ℝ) (hz : z ∈ angles ×ˢ samples) :
      {r | r ∈ Icc lo hi ∧ b₁-p ≤ g z.1 z.2 r ∧ g z.1 z.2 r < b₂-p} =
      {r | r ∈ Icc 0 R ∧ b₁ ≤ f z r ∧ f z r < b₂} := by
    obtain ⟨_,_,heq⟩ := hCover ⟨z,⟨Ioo_subset_Icc_self hz.1,hz.2⟩⟩
    rw [heq]
    ext r
    change (_ ∧ b₁-p ≤ f z r-p ∧ f z r-p < b₂-p) ↔ _
    simp only [sub_le_sub_iff_right,sub_lt_sub_iff_right]
    rfl
  let mass' (z : ℝ × ℝ) :=
    (∫ r in {r | r ∈ Icc lo hi ∧ b₁-p ≤ g z.1 z.2 r ∧ g z.1 z.2 r < b₂-p} ∩
      {r | r*(cos z.1/√H-sin z.1/√D) ≤ (x₂-x₁)/d}, weight z r)/(b₂-p-(b₁-p))
  have hAE : ∀ᵐ z ∂μ.prod ν, z ∈ angles ×ˢ samples :=
    (Measure.ae_prod_iff_ae_ae (measurableSet_Ioo.prod measurableSet_Icc)).mpr
      ((ae_restrict_mem measurableSet_Ioo).mono fun θ hθ =>
        (ae_restrict_mem measurableSet_Icc).mono fun u hu => ⟨hθ,hu⟩)
  have hSame : mass' =ᵐ[μ.prod ν] mass := by
    filter_upwards [hAE] with z hz
    dsimp only [mass',mass,shell]
    rw [hBand z hz,hDiv]
  have hFace' : ∀ θ ∈ Icc (-π) π, ∀ u ∈ Icc (0:ℝ) 1, ∀ s ∈ Icc (r₀/2) R,
      s*(cos θ/√H-sin θ/√D) = (x₂-x₁)/d →
      κ*((x₁+d*(s*cos θ/√H)-m)/d)^2 ≤ g θ u s+J*t^2 :=
    fun θ hθ u hu => (hData (θ,u) ⟨hθ,hu⟩).2.2.2
  have h := hCompare hMono hFace' (hMass.congr hSame.symm) hDensity ?_
  · change |(∫ z, mass' z ∂μ.prod ν) - ∫ z, density z ∂μ.prod ν| ≤ _ at h
    rw [integral_congr_ae hSame] at h
    apply h.trans
    dsimp only [ε,δ]
    let A := ((2/(2*r₀))*(U+K*(2*U+1)) +
        (2*(K*a)/(2*r₀)^2)*(U+2*((2*U+1)/r₀)))*(2*π)
    let C := ((2*Wmax+K*a)/(2*r₀))*(3*π*(√(H+D)*√((B+J)/κ)/(r₀/2)))
    have hC : 0 ≤ C := by dsimp [C]; positivity
    calc
      _ = A*e+C*t := by dsimp [A,C]; ring
      _ ≤ (A+C)*e := by rw [add_mul]; exact add_le_add_right (mul_le_mul_of_nonneg_left hte hC) _
  · intro z hz
    have hz' : z ∈ Icc (-π) π ×ˢ samples := ⟨Ioo_subset_Icc_self hz.1,hz.2⟩
    obtain ⟨hMod,hCont,hVal,_⟩ := hData z hz'
    obtain ⟨hStart,hEnd,_⟩ := hCover ⟨z,hz'⟩
    refine ⟨?_,?_,?_,?_,?_,hCont.mono hSub,?_⟩
    · dsimp [g]
      linarith only [hStart]
    · dsimp [g]
      linarith only [hEnd]
    · rw [abs_mul,abs_of_pos ha]
      exact mul_le_mul_of_nonneg_right hMod ha.le
    · intro r hr
      exact ((hVal r (hSub hr)).2.1.sub_const p)
    · intro r hr
      have hr' := Ioo_subset_Icc_self hr
      have h := (hVal r (hSub hr')).2.2.1
      have hR := (hRad r hr').2
      constructor
      · have hLow := hLo.trans hr.1.le
        linarith only [hLow,hSlopeSmall,(abs_le.mp h).1]
      · dsimp [δ]
        have hDouble : |2*(r-r₀)| ≤ 2*(((2*U+1)/r₀)*e) := by
          simpa only [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] using
            (mul_le_mul_of_nonneg_left hR (by norm_num : (0:ℝ)≤2))
        rw [show f' z r-2*r₀ = (f' z r-2*r)+2*(r-r₀) by ring]
        exact ((abs_add_le ..).trans (add_le_add h hDouble)).trans_eq (by ring)
    · intro r hr
      have hW := (hVal r (hSub hr)).2.2.2
      refine ⟨hW.2,?_⟩
      rw [show weight z r - model z.1*a =
        (weight z r - model z.1*r^2) + model z.1*(r^2-a) by ring]
      apply (abs_add_le ..).trans
      rw [abs_mul]
      exact (add_le_add hW.1
        (mul_le_mul hMod (hRad r hr).1 (abs_nonneg _) hK)).trans_eq (by dsimp [ε]; ring)



set_option autoImplicit false
set_option relaxedAutoImplicit false
set_option maxHeartbeats 2000000


/-- The error after division by the actual energy band width is linear in the chart error.
The face growth condition controls the contribution from ray segments excluded by the cap. -/
theorem normalized_planar_cutoff_shell_rate
    {H D G k R d x₁ x₂ m t e U J B κ b₁ b₂ p Wmax : ℝ}
    (hH : 0 < H) (hD : 0 < D) (hG : 0 < G) (hk : 0 ≤ k) (hd : 0 < d)
    (ht : 0 < t) (hte : t ≤ e) (hκ : 0 < κ) (hBJ : 0 ≤ B+J)
    (hCap : 1/2 ≤ (x₂-x₁)/d) (hU : 0 ≤ U) (hWmax : 0 ≤ Wmax)
    (hb : b₁ < b₂) (hUpper : b₂-p ≤ B*t^2)
    (energy : (ℝ × ℝ) × ℝ → ℝ) (derivative : ℝ × ℝ → ℝ → ℝ) (w : ℝ × ℝ → ℝ) :
    let a := H*D/(H+D)
    let r₀ := √a
    let samples := Icc (0:ℝ) 1
    let ν := (volume : Measure ℝ).restrict samples
    let P (z : ℝ × ℝ) (r : ℝ) := viaEllipse H D r z.1
    let f (z : ℝ × ℝ) (r : ℝ) := energy (P z r,z.2)
    let radWeight (z : ℝ × ℝ) (r : ℝ) := (r/(√H*√D))*w (P z r)
    let model (θ : ℝ) := 8*k*|sin θ|/(G*√H)
    let K := 8*k/(G*√H)
    let Disk := {q : ℝ × ℝ | H*q.1^2+D*q.2^2 ≤ R^2}
    let A := {q : (ℝ × ℝ) × ℝ | q.1 ∈ Disk ∧ q.1.1-q.1.2 ≤ (x₂-x₁)/d ∧
      b₁ ≤ energy q ∧ energy q < b₂}
    √a < R → (2*U+1)*e ≤ a/4 → U*e ≤ r₀/2 → a+(2*U+1)*e ≤ R^2 →
    |b₁-a| ≤ U*e → |b₂-a| ≤ U*e →
    ContinuousOn energy (Disk ×ˢ univ) → ContinuousOn w Disk →
    (∀ z ∈ Icc (-π) π ×ˢ samples,
      ContinuousOn (radWeight z) (Icc 0 R) ∧
      (∀ r ∈ Icc 0 R, |f z r-r^2| ≤ U*e ∧ HasDerivAt (f z) (derivative z r) r ∧
        |derivative z r-2*r| ≤ U*e ∧ |radWeight z r-model z.1*r^2| ≤ U*e ∧
        |radWeight z r| ≤ Wmax) ∧
      ∀ s ∈ Icc (r₀/2) R, s*(cos z.1/√H-sin z.1/√D) = (x₂-x₁)/d →
        κ*((x₁+d*(s*cos z.1/√H)-m)/d)^2 ≤ f z s - p + J*t^2) →
    |(∫ q, A.indicator (fun q => w q.1) q ∂volume.prod ν)/(b₂-b₁) - 16*k*r₀/(G*√H)| ≤
      (((2/(2*r₀))*(U+K*(2*U+1)) +
        (2*(K*a)/(2*r₀)^2)*(U+2*((2*U+1)/r₀)))*(2*π) +
        ((2*Wmax+K*a)/(2*r₀))*(3*π*(√(H+D)*√((B+J)/κ)/(r₀/2))))*e := by
  intro a r₀ samples ν P f radWeight model K Disk A hR hSmall hSlopeSmall hFit hb₁ hb₂ hE hW hData
  have ha : 0 < a := by dsimp [a]; positivity
  have hr₀ : 0 < r₀ := sqrt_pos.mpr ha
  have hR₀ : 0 ≤ R := hr₀.le.trans hR.le
  let angles := Ioo (-π) π
  let μ := (volume : Measure ℝ).restrict angles
  let mass (z : ℝ × ℝ) :=
    (∫ r in {r | r ∈ Icc 0 R ∧ b₁ ≤ f z r ∧ f z r < b₂} ∩
      {r | r*(cos z.1/√H-sin z.1/√D) ≤ (x₂-x₁)/d}, radWeight z r)/(b₂-b₁)
  let density (z : ℝ × ℝ) := model z.1*a/(2*r₀)
  obtain ⟨hMass,hIdentity⟩ := planar_cutoff_shell_polar_identity hH hD hR₀
    (energy := fun (_ : Unit) => energy) (w := fun _ => w) (b₁ := fun _ => b₁)
    (b₂ := fun _ => b₂) (step := fun _ => b₂-b₁) (cap := fun _ => (x₂-x₁)/d) () hE hW
  change Integrable mass (μ.prod ν) at hMass
  change (∫ q, A.indicator (fun q => w q.1) q ∂volume.prod ν)/(b₂-b₁) =
    ∫ z, mass z ∂μ.prod ν at hIdentity
  let _ : IsFiniteMeasure μ := isFiniteMeasure_restrict.mpr
    (ne_top_of_le_ne_top isCompact_Icc.measure_lt_top.ne (measure_mono Ioo_subset_Icc_self))
  let _ : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
  have hK₀ : 0 ≤ K := by dsimp [K]; positivity
  have hModel (θ : ℝ) : |model θ| ≤ K := by
    have hSin := abs_sin_le_one θ
    have hEq : model θ = K*|sin θ| := by dsimp [model,K]; ring
    rw [hEq,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hSin hK₀).trans_eq (mul_one _)
  have hInt : Integrable density (μ.prod ν) := by
    apply (integrable_const (K*a/(2*r₀))).mono'
      (show AEStronglyMeasurable density (μ.prod ν) by unfold density model; fun_prop)
    filter_upwards [] with z
    rw [Real.norm_eq_abs]
    dsimp [density]
    rw [abs_div,abs_mul,abs_of_pos ha,abs_of_pos (by positivity : 0 < 2*r₀)]
    gcongr
    exact hModel z.1
  have hRate := elliptic_band_rate_from_uniform_data hH hD hd ht hte hκ hBJ hCap hU hK₀ hWmax
    hb hUpper f derivative radWeight model hR hSmall hSlopeSmall hFit hb₁ hb₂ hMass hInt
    (fun z hz => ⟨hModel z.1,hData z hz⟩)
  have hDensity : (∫ z, density z ∂μ.prod ν) = 16*k*r₀/(G*√H) := by
    change (∫ z : ℝ × ℝ, model z.1*a/(2*r₀) ∂μ.prod ν) = _
    have hDens (z : ℝ × ℝ) :
        model z.1*a/(2*r₀) =
        (8*D*k*r₀*|sin z.1|/(√D*G)*(r₀/(√H*√D)))/(2*r₀) * (1:ℝ) := by
      dsimp [model]
      field_simp [hG.ne',(sqrt_pos.mpr hH).ne',(sqrt_pos.mpr hD).ne',hr₀.ne']
      rw [sq_sqrt hD.le,show r₀^2=a from sq_sqrt ha.le]
    simp_rw [hDens]
    let aux (θ : ℝ) := (8*D*k*r₀*|sin θ|/(√D*G)*(r₀/(√H*√D)))/(2*r₀)
    change (∫ z : ℝ × ℝ, aux z.1 * (fun _ : ℝ => (1:ℝ)) z.2 ∂μ.prod ν) = _
    rw [integral_prod_mul (μ := μ) (ν := ν) aux (fun _ : ℝ => (1:ℝ)),integral_const,smul_eq_mul]
    have hν : ν.real univ = 1 := by simp [ν,samples,measureReal_restrict_apply MeasurableSet.univ]
    rw [hν,one_mul,mul_one]
    change (∫ θ in angles, aux θ) = _
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le (by linarith only [pi_pos])]
    exact polar_cutoff_coefficient hH hD hG
  rw [hIdentity,← hDensity]
  exact hRate


end

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.CutoffResponse.BandRate
