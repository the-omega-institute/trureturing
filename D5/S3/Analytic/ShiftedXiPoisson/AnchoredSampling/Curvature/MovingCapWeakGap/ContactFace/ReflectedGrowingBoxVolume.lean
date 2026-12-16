/- GID: D5/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ReflectedGrowingBoxVolume
   generality: I
   mirror-B: D5/B/S3/Analytic/ShiftedXiPoisson/AnchoredSampling/Curvature/MovingCapWeakGap/ContactFace/ReflectedGrowingBoxVolume
   mirror-E: none(waiver:noncomputational-analytic-estimate)
   anchors: []
   utility: none
   digest: The growing-box volume coefficient and square-root error for the quadratic reflected gates. -/

import D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedBoxVolume
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedGrowingBoxVolume

open D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedBoxVolume

open Set MeasureTheory
open scoped ENNReal
open scoped symmDiff Interval

private theorem shifted_open_intervals_real {s r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    volume.real (Ioo (s-r) (s+r) ∆ Ioo (-s-r) (-s+r)) = 4 * min s r := by
  let left := Ioo (s-r) (s+r)
  let right := Ioo (-s-r) (-s+r)
  have hleft : MeasurableSet left := measurableSet_Ioo
  have hright : MeasurableSet right := measurableSet_Ioo
  have hoverlap : left ∩ right = Ioo (s-r) (-s+r) := by
    ext x
    simp only [left, right, mem_inter_iff, mem_Ioo]
    constructor
    · intro h
      exact ⟨h.1.1, h.2.2⟩
    · intro h
      exact ⟨⟨h.1, by linarith [h.2]⟩, ⟨by linarith [h.1], h.2⟩⟩
  change volume.real (left ∆ right) = _
  have hleftFinite : volume left ≠ ⊤ := by
    simp [left, Real.volume_Ioo]
  have hrightFinite : volume right ≠ ⊤ := by
    simp [right, Real.volume_Ioo]
  rw [measureReal_symmDiff_eq hleft hright hleftFinite hrightFinite]
  have h₁ := measureReal_sdiff_add_inter (μ := (volume : Measure ℝ)) (s := left) hright
    (h := hleftFinite)
  have h₂ := measureReal_sdiff_add_inter (μ := (volume : Measure ℝ)) (s := right) hleft
    (h := hrightFinite)
  rw [inter_comm right left] at h₂
  rw [hoverlap, Real.volume_real_Ioo, Real.volume_real_Ioo_of_le (by linarith : s-r ≤ s+r)] at h₁
  rw [hoverlap, Real.volume_real_Ioo, Real.volume_real_Ioo_of_le (by linarith : -s-r ≤ -s+r)] at h₂
  rcases le_total s r with h | h
  · rw [min_eq_left h]
    rw [max_eq_left (by linarith : 0 ≤ (-s+r)-(s-r))] at h₁ h₂
    linarith
  · rw [min_eq_right h]
    rw [max_eq_right (by linarith : (-s+r)-(s-r) ≤ 0)] at h₁ h₂
    linarith

private theorem shifted_vertical_slice_real {g s x : ℝ} (hg : 0 < g) (hs : 0 ≤ s) :
    volume.real ({b : ℝ | g*(b-s)^2 < x} ∆ {b : ℝ | g*(b+s)^2 < x}) =
      4 * min s (Real.sqrt (x/g)) := by
  by_cases hx : 0 < x
  · let r := Real.sqrt (x/g)
    have hr : 0 ≤ r := Real.sqrt_nonneg _
    have hrs : r^2 = x/g := Real.sq_sqrt (by positivity)
    have hcut (z b : ℝ) : g*(b-z)^2 < x ↔ b ∈ Ioo (z-r) (z+r) := by
      rw [mul_comm g, ← lt_div_iff₀ hg, ← hrs, sq_lt_sq, abs_of_nonneg hr]
      constructor
      · intro h
        exact ⟨by linarith [(abs_lt.mp h).1], by linarith [(abs_lt.mp h).2]⟩
      · intro h
        exact abs_lt.mpr ⟨by linarith [h.1], by linarith [h.2]⟩
    rw [show {b : ℝ | g*(b-s)^2 < x} = Ioo (s-r) (s+r) by ext b; exact hcut s b,
        show {b : ℝ | g*(b+s)^2 < x} = Ioo (-s-r) (-s+r) by ext b; simpa only [mem_ofPred_eq, sub_neg_eq_add] using hcut (-s) b]
    exact shifted_open_intervals_real hs hr
  · have hempty (z : ℝ) : {b : ℝ | g*(b-z)^2 < x} = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro b hb
      exact (not_lt_of_ge ((le_of_not_gt hx).trans (by positivity : 0 ≤ g*(b-z)^2))) hb
    rw [hempty s, show {b : ℝ | g*(b+s)^2 < x} = ∅ by simpa only [sub_neg_eq_add] using hempty (-s)]
    simp [Measure.real, Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (le_of_not_gt hx) hg.le), min_eq_right hs]


private noncomputable def sliceWidth (c g s y u : ℝ) : ℝ :=
  4 * min s (Real.sqrt ((y-c*u^2)/g))

private theorem integral_sliceWidth_bounds {c g s y : ℝ} (hc : 0 < c) (hg : 0 < g) (hs : 0 ≤ s) :
    Integrable (sliceWidth c g s y) ∧
    8*s*Real.sqrt ((y-g*s^2)/c) ≤ (∫ u : ℝ, sliceWidth c g s y u) ∧
    (∫ u : ℝ, sliceWidth c g s y u) ≤ 8*s*Real.sqrt (y/c) := by
  let l := Real.sqrt ((y-g*s^2)/c)
  let h := Real.sqrt (y/c)
  let lower := (Ioo (-l) l).indicator (fun _ : ℝ => 4*s)
  let upper := (Ioo (-h) h).indicator (fun _ : ℝ => 4*s)
  have lowerInt : Integrable lower := by
    dsimp [lower]
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by simp [Real.volume_Ioo]) enorm_ne_top
  have upperInt : Integrable upper := by
    dsimp [upper]
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by simp [Real.volume_Ioo]) enorm_ne_top
  have widthNonneg (u : ℝ) : 0 ≤ sliceWidth c g s y u :=
    mul_nonneg (by norm_num) (le_min hs (Real.sqrt_nonneg _))
  have hLower (u : ℝ) : lower u ≤ sliceWidth c g s y u := by
    by_cases hu : u ∈ Ioo (-l) l
    · dsimp [lower]
      rw [indicator_of_mem hu]
      have hul : |u| < l := abs_lt.mpr hu
      have hl : 0 < l := (abs_nonneg u).trans_lt hul
      have hsub : 0 < (y-g*s^2)/c := Real.sqrt_pos.mp hl
      have hsq : u^2 < (y-g*s^2)/c := by
        rw [← Real.sq_sqrt hsub.le, sq_lt_sq, abs_of_nonneg hl.le]
        exact hul
      have hsqrt : s ≤ Real.sqrt ((y-c*u^2)/g) := by
        apply Real.le_sqrt_of_sq_le
        apply (le_div_iff₀ hg).mpr
        have hh := (lt_div_iff₀ hc).mp hsq
        linarith only [hh, show u^2*c = c*u^2 by ring, show s^2*g = g*s^2 by ring]
      simp [sliceWidth, min_eq_left hsqrt]
    · dsimp [lower]
      rw [indicator_of_notMem hu]
      exact widthNonneg u
  have hUpper (u : ℝ) : sliceWidth c g s y u ≤ upper u := by
    by_cases hu : u ∈ Ioo (-h) h
    · dsimp [upper]
      rw [indicator_of_mem hu]
      exact mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)
    · dsimp [upper]
      rw [indicator_of_notMem hu]
      have hn : y-c*u^2 ≤ 0 := by
        by_contra! hp
        have hp' : u^2 < y/c := (lt_div_iff₀ hc).mpr (by linarith only [hp, show u^2*c = c*u^2 by ring])
        have hy : 0 < y/c := (sq_nonneg u).trans_lt hp'
        rw [← Real.sq_sqrt hy.le, sq_lt_sq, abs_of_nonneg (Real.sqrt_nonneg _)] at hp'
        exact hu (abs_lt.mp hp')
      simp [sliceWidth, Real.sqrt_eq_zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hn hg.le), min_eq_right hs]
  have widthInt : Integrable (sliceWidth c g s y) := by
    apply upperInt.mono'
    · apply Continuous.aestronglyMeasurable
      unfold sliceWidth
      fun_prop
    · exact Filter.Eventually.of_forall fun u => by simpa only [Real.norm_eq_abs, abs_of_nonneg (widthNonneg u)] using hUpper u
  have lowerId : (∫ u : ℝ, lower u) = 8*s*l := by
    dsimp [lower]
    rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by dsimp [l]; linarith [Real.sqrt_nonneg ((y-g*s^2)/c)])]
    simp only [smul_eq_mul]
    ring
  have upperId : (∫ u : ℝ, upper u) = 8*s*h := by
    dsimp [upper]
    rw [integral_indicator_const _ measurableSet_Ioo, Real.volume_real_Ioo_of_le (by dsimp [h]; linarith [Real.sqrt_nonneg (y/c)])]
    simp only [smul_eq_mul]
    ring
  exact ⟨widthInt, lowerId ▸ integral_mono lowerInt widthInt hLower, upperId ▸ integral_mono widthInt upperInt hUpper⟩


private theorem translated_gate_inside_box {c g s shift B v u b : ℝ}
    (hc : 0 < c) (hg : 0 < g) (hB : 0 < B) (hs : |s| ≤ B/2)
    (hshift : shift ≤ B) (hcB : 2 ≤ c*B) (hgB : 8 ≤ g*B) (hv : v ≤ B)
    (hgate : c*u^2 + g*(b-s)^2 < v+shift) :
    u ∈ Icc (-B) B ∧ b ∈ Icc (-B) B := by
  have hu : c*u^2 ≤ 2*B := by
    have hp : 0 ≤ g*(b-s)^2 := by positivity
    linarith only [hgate,hp,hv,hshift]
  have hb : g*(b-s)^2 ≤ 2*B := by
    have hp : 0 ≤ c*u^2 := by positivity
    linarith only [hgate,hp,hv,hshift]
  have hu2 : u^2 ≤ B^2 := by
    have hc' := mul_le_mul_of_nonneg_right hcB hB.le
    have hm : c*u^2 ≤ c*B^2 := by nlinarith only [hu,hc']
    exact le_of_mul_le_mul_left hm hc
  have hb2 : (b-s)^2 ≤ (B/2)^2 := by
    have hg' := mul_le_mul_of_nonneg_right hgB hB.le
    have hm : g*(b-s)^2 ≤ g*(B/2)^2 := by nlinarith only [hb,hg']
    exact le_of_mul_le_mul_left hm hg
  have huAbs : |u| ≤ B := by
    simpa only [Real.sqrt_sq hB.le] using Real.abs_le_sqrt hu2
  have hbAbs : |b-s| ≤ B/2 := by
    have hHalf : 0 ≤ B/2 := by positivity
    simpa only [Real.sqrt_sq hHalf] using Real.abs_le_sqrt hb2
  have hbBound : |b| ≤ B := by
    have h := abs_add_le (b-s) s
    rw [sub_add_cancel] at h
    linarith only [h,hbAbs,hs]
  exact ⟨abs_le.mp huAbs,abs_le.mp hbBound⟩


private theorem shifted_vertical_slice {g s x : ℝ} (hg : 0 < g) (hs : 0 ≤ s) :
    volume ({b : ℝ | g*(b-s)^2 < x} ∆ {b : ℝ | g*(b+s)^2 < x}) =
      ENNReal.ofReal (4 * min s (Real.sqrt (x/g))) := by
  rw [← shifted_vertical_slice_real hg hs, Measure.real, ENNReal.ofReal_toReal]
  have hFinite (center : ℝ) : volume {b : ℝ | g*(b-center)^2 < x} ≠ ⊤ := by
    have hsSet : {b : ℝ | g*(b-center)^2 < x} ⊆
        Icc (center-Real.sqrt (x/g)) (center+Real.sqrt (x/g)) := by
      intro b hb
      have hab : (b-center)^2 < x/g := (lt_div_iff₀ hg).mpr (by
        simpa only [mul_comm g, mem_ofPred_eq] using hb)
      have h := Real.abs_le_sqrt hab.le
      exact ⟨by linarith [(abs_le.mp h).1], by linarith [(abs_le.mp h).2]⟩
    exact measure_ne_top_of_subset hsSet (by simp [Real.volume_Icc])
  exact measure_symmDiff_ne_top (hFinite s) (by simpa only [sub_neg_eq_add] using hFinite (-s))

private def heightGate (B c g shift s : ℝ) : Set ((ℝ × ℝ) × ℝ) :=
  {p | p.2 ∈ Icc 0 B ∧ c*p.1.1^2+g*(p.1.2-s)^2 < p.2+shift}

private theorem heightGate_measurable (B c g shift s : ℝ) : MeasurableSet (heightGate B c g shift s) :=
  by
    have left : Measurable (fun p : (ℝ × ℝ) × ℝ => c*p.1.1^2+g*(p.1.2-s)^2) := by fun_prop
    have right : Measurable (fun p : (ℝ × ℝ) × ℝ => p.2+shift) := by fun_prop
    exact (measurable_snd measurableSet_Icc).inter (measurableSet_lt left right)

private theorem height_slice_mass {B c g shift s v : ℝ} (hc : 0 < c) (hg : 0 < g) (hs : 0 ≤ s)
    (hv : v ∈ Icc 0 B) :
    (volume : Measure (ℝ × ℝ)) ((fun (z : ℝ × ℝ) => (z,v)) ⁻¹'
      (heightGate B c g shift s ∆ heightGate B c g shift (-s))) =
        ENNReal.ofReal (∫ u : ℝ, sliceWidth c g s (v+shift) u) := by
  let S := ((fun (z : ℝ × ℝ) => (z,v)) ⁻¹' (heightGate B c g shift s ∆ heightGate B c g shift (-s)))
  have hS : MeasurableSet S := ((heightGate_measurable ..).symmDiff (heightGate_measurable ..)).preimage (by fun_prop)
  change (volume.prod volume) S = _
  rw [Measure.prod_apply hS]
  have hFiber (u : ℝ) : Prod.mk u ⁻¹' S =
      {b : ℝ | g*(b-s)^2 < v+shift-c*u^2} ∆ {b : ℝ | g*(b+s)^2 < v+shift-c*u^2} := by
    ext b
    change (((u,b),v) ∈ (heightGate B c g shift s ∆ heightGate B c g shift (-s))) ↔ _
    simp only [heightGate, Set.mem_symmDiff, mem_ofPred_eq, hv, true_and, sub_neg_eq_add,
      lt_sub_iff_add_lt, add_comm (c*u^2)]
  simp_rw [hFiber, shifted_vertical_slice hg hs]
  exact (ofReal_integral_eq_lintegral_ofReal (integral_sliceWidth_bounds hc hg hs).1
    (Filter.Eventually.of_forall fun _ => mul_nonneg (by norm_num) (le_min hs (Real.sqrt_nonneg _)))).symm


private theorem height_mass_bounds {B c g s shift : ℝ} (hB : 0 ≤ B) (hc : 0 < c) (hg : 0 < g) (hs : 0 ≤ s) :
    let V := volume.real (heightGate B c g shift s ∆ heightGate B c g shift (-s))
    let K := 8*s/Real.sqrt c
    K * (∫ v in (0:ℝ)..B, Real.sqrt (v+(shift-g*s^2))) ≤ V ∧
      V ≤ K * (∫ v in (0:ℝ)..B, Real.sqrt (v+shift)) := by
  intro V K
  let S := heightGate B c g shift s ∆ heightGate B c g shift (-s)
  let I := Icc (0:ℝ) B
  let m (v : ℝ) := (volume : Measure (ℝ × ℝ)) ((fun (z : ℝ × ℝ) => (z,v)) ⁻¹' S)
  have hS : MeasurableSet S := (heightGate_measurable ..).symmDiff (heightGate_measurable ..)
  have hVol : volume S = ∫⁻ v in I, m v := by
    change (volume.prod volume) S = _
    rw [Measure.prod_apply_symm hS, ← lintegral_indicator (show MeasurableSet I from measurableSet_Icc)]
    congr 1
    funext v
    by_cases hv : v ∈ I
    · rw [indicator_of_mem hv]
    · rw [indicator_of_notMem hv]
      have hEmpty : (fun (z : ℝ × ℝ) => (z,v)) ⁻¹' S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro z hz
        change (z,v) ∈ S at hz
        rcases Set.mem_symmDiff.mp hz with h|h
        · exact hv h.1.1
        · exact hv h.1.1
      change volume ((fun (z : ℝ × ℝ) => (z,v)) ⁻¹' S) = _
      rw [hEmpty,measure_empty]
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let f (offset v : ℝ) := K*Real.sqrt (v+offset)
  have hNN (offset : ℝ) : 0 ≤ᵐ[(volume : Measure ℝ).restrict I] f offset :=
    Filter.Eventually.of_forall fun _ => mul_nonneg hK (Real.sqrt_nonneg _)
  have hInt (offset : ℝ) : IntegrableOn (f offset) I := by
    apply Continuous.integrableOn_Icc
    unfold f
    fun_prop
  have hLintegral (offset : ℝ) : (∫⁻ v in I, ENNReal.ofReal (f offset v)) =
      ENNReal.ofReal (K * (∫ v in (0:ℝ)..B, Real.sqrt (v+offset))) := by
    rw [← ofReal_integral_eq_lintegral_ofReal (hInt offset) (hNN offset)]
    dsimp only [I, f]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hB, intervalIntegral.integral_const_mul]
  have hPoint (v : ℝ) (hv : v ∈ I) :
      ENNReal.ofReal (f (shift-g*s^2) v) ≤ m v ∧ m v ≤ ENNReal.ofReal (f shift v) := by
    simp only [m, S, height_slice_mass hc hg hs hv]
    obtain ⟨_,hLo,hHi⟩ := integral_sliceWidth_bounds (s:=s) (y:=v+shift) hc hg hs
    simp only [Real.sqrt_div' _ hc.le] at hLo hHi
    unfold f K
    rw [show v+(shift-g*s^2) = v+shift-g*s^2 by ring]
    constructor
    · apply ENNReal.ofReal_le_ofReal
      convert hLo using 1
      ring
    · apply ENNReal.ofReal_le_ofReal
      convert hHi using 1
      ring
  have hLo := lintegral_mono_ae (μ := (volume : Measure ℝ).restrict I) ((ae_restrict_iff' (show MeasurableSet I from measurableSet_Icc)).mpr
    (Filter.Eventually.of_forall fun v hv => (hPoint v hv).1))
  have hHi := lintegral_mono_ae (μ := (volume : Measure ℝ).restrict I) ((ae_restrict_iff' (show MeasurableSet I from measurableSet_Icc)).mpr
    (Filter.Eventually.of_forall fun v hv => (hPoint v hv).2))
  rw [hLintegral,← hVol] at hLo hHi
  have hTop : volume S ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hHi
  have hShiftNonneg (offset : ℝ) : 0 ≤ K * (∫ v in (0:ℝ)..B, Real.sqrt (v+offset)) := by
    exact mul_nonneg hK (intervalIntegral.integral_nonneg hB fun _ _ => Real.sqrt_nonneg _)
  change _ ≤ (volume S).toReal ∧ (volume S).toReal ≤ _
  exact ⟨by simpa only [ENNReal.toReal_ofReal (hShiftNonneg _)] using ENNReal.toReal_mono hTop hLo,
    by simpa only [ENNReal.toReal_ofReal (hShiftNonneg _)] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hHi⟩




noncomputable def modelMass (B A G a k ell : ℝ) : ℝ :=
  (∫⁻ z in baseBox B, ENNReal.ofReal
    |clip B ((A*z.1^2+G*z.2^2-4*k*a*z.2-ell)/(2*a)) -
      clip B ((A*z.1^2+G*z.2^2+4*k*a*z.2-ell)/(2*a))|).toReal

private theorem modelMass_eq_translated_volume {B A G a k ell : ℝ}
    (hB : 0 < B) (hA : 0 < A) (hG : 0 < G) (ha : 0 < a)
    (hs : |k/(G/(2*a))| ≤ B/2) (hshift : ell/(2*a)+(G/(2*a))*(k/(G/(2*a)))^2 ≤ B)
    (hcB : 2 ≤ A/(2*a)*B) (hgB : 8 ≤ G/(2*a)*B) :
    let c := A/(2*a)
    let g := G/(2*a)
    let s := k/g
    let shift := ell/(2*a)+g*s^2
    modelMass B A G a k ell = volume.real (heightGate B c g shift s ∆ heightGate B c g shift (-s)) := by
  intro c g s shift
  let f (d : ℝ) (z : ℝ × ℝ) := A*z.1^2+G*z.2^2-4*d*a*z.2
  have hTwo : 0 < 2*a := by positivity
  have hc : 0 < c := by dsimp [c]; positivity
  have hg : 0 < g := by dsimp [g]; positivity
  have hIdent (d : ℝ) (hd : |d| = |s|) (hd' : d = s ∨ d = -s) :
      heightGate B c g shift d = sublevel B ell (fun p => f (g*d) p.1-2*a*p.2) := by
    have hd2 : d^2=s^2 := by rcases hd' with rfl|rfl <;> ring
    have hBound : |d| ≤ B/2 := hd ▸ hs
    have hCut (u b v : ℝ) : c*u^2+g*(b-d)^2 < v+shift ↔ f (g*d) (u,b)-2*a*v < ell := by
      have hp : (c*u^2+g*(b-d)^2-(v+shift))*(2*a) = f (g*d) (u,b)-2*a*v-ell := by
        dsimp [shift,f,c,g]
        rw [show (b-d)^2=b^2-2*b*d+d^2 by ring,hd2]
        field_simp
        ring
      constructor
      · intro h
        have hh := mul_neg_of_neg_of_pos (sub_neg.mpr h) hTwo
        exact sub_neg.mp (hp ▸ hh)
      · intro h
        have hh : (c*u^2+g*(b-d)^2-(v+shift))*(2*a) < 0 := hp.symm ▸ sub_neg.mpr h
        exact sub_neg.mp (neg_of_mul_neg_left hh hTwo.le)
    ext p
    change p.2 ∈ Icc 0 B ∧ c*p.1.1^2+g*(p.1.2-d)^2 < p.2+shift ↔
      (p.1 ∈ baseBox B ∧ p.2 ∈ Icc 0 B) ∧ f (g*d) p.1 -2*a*p.2 < ell
    constructor
    · intro h
      exact ⟨⟨translated_gate_inside_box hc hg hB hBound hshift hcB hgB h.1.2 h.2,h.1⟩,
        (hCut ..).mp h.2⟩
    · intro h
      exact ⟨h.1.2,(hCut ..).mpr h.2⟩
  have hGS : g*s = k := by dsimp [s]; field_simp
  have hNeg : g*(-s) = -k := by rw [mul_neg,hGS]
  rw [hIdent s rfl (Or.inl rfl), hIdent (-s) (abs_neg _) (Or.inr rfl),hGS,hNeg]
  have hp : Measurable (f k) := by dsimp [f]; fun_prop
  have hn : Measurable (f (-k)) := by dsimp [f]; fun_prop
  have h := model_disagreement_integral (B:=B) (a:=a) (ell:=ell) hB.le ha hp hn
  dsimp only at h
  unfold Measure.real
  rw [h]
  unfold modelMass f
  simp only [mul_neg, neg_mul, sub_neg_eq_add]


private noncomputable def primitive (x : ℝ) : ℝ := (2/3) * Real.sqrt x ^ 3

private theorem sqrt_integral_from_zero (x : ℝ) : (∫ v in (0:ℝ)..x, Real.sqrt v) = primitive x := by
  by_cases hx : 0 ≤ x
  · simp only [Real.sqrt_eq_rpow]
    rw [integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < 1/2))]
    norm_num
    rw [primitive, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hx]
    ring_nf
  · have h : (∫ v in (0:ℝ)..x, Real.sqrt v) = ∫ _ : ℝ in (0:ℝ)..x, (0:ℝ) := by
      apply intervalIntegral.integral_congr
      intro v hv
      have hle : v ≤ 0 := by
        rw [uIcc_of_ge (le_of_not_ge hx)] at hv
        exact hv.2
      exact Real.sqrt_eq_zero_of_nonpos hle
    rw [h, primitive, Real.sqrt_eq_zero_of_nonpos (le_of_not_ge hx)]
    simp

private theorem shifted_sqrt_integral (B x : ℝ) :
    (∫ v in (0:ℝ)..B, Real.sqrt (v+x)) = primitive (B+x)-primitive x := by
  rw [intervalIntegral.integral_comp_add_right, zero_add]
  rw [← sqrt_integral_from_zero (B+x), ← sqrt_integral_from_zero x]
  exact (intervalIntegral.integral_interval_sub_left
    (Real.continuous_sqrt.intervalIntegrable 0 (B+x))
    (Real.continuous_sqrt.intervalIntegrable 0 x)).symm


private theorem shifted_sqrt_integral_error {B x : ℝ} (hB : 1 ≤ B) (hx : |x| ≤ B) :
    |(∫ v in (0:ℝ)..B, Real.sqrt (v+x)) - primitive B| ≤
      ((10/3)*|x| + primitive x)*Real.sqrt B := by
  rw [shifted_sqrt_integral]
  let a := Real.sqrt (B+x)
  let b := Real.sqrt B
  have hBpos : 0 < B := by linarith
  have hbpos : 0 < b := Real.sqrt_pos.mpr hBpos
  have hb1 : 1 ≤ b := by
    exact (Real.le_sqrt' (by norm_num : 0 < (1:ℝ))).mpr (by simpa)
  have ha : 0 ≤ a := Real.sqrt_nonneg _
  have ha2 : a^2 = B+x := Real.sq_sqrt (by linarith only [(abs_le.mp hx).1])
  have hb2 : b^2 = B := Real.sq_sqrt hBpos.le
  have hProd : |a-b| * (a+b) = |x| := by
    rw [← abs_of_nonneg (show 0 ≤ a+b by positivity), ← abs_mul]
    congr 1
    nlinarith only [ha2,hb2]
  have hDifference : |a-b| * b ≤ |x| := by
    rw [← hProd]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left ha) (abs_nonneg _)
  have hWeight : a^2 + a*b + b^2 ≤ 5*B := by
    nlinarith only [ha2,hb2,(abs_le.mp hx).2,sq_nonneg (a-b),hBpos]
  have hCube : |a^3-b^3| ≤ 5*|x| * b := by
    rw [show a^3-b^3 = (a-b)*(a^2+a*b+b^2) by ring, abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ a^2+a*b+b^2)]
    calc
      _ ≤ |a-b| * (5*B) := mul_le_mul_of_nonneg_left hWeight (abs_nonneg _)
      _ = 5*(|a-b| * b)*b := by rw [← hb2]; ring
      _ ≤ _ := by gcongr
  have hNonneg : 0 ≤ primitive x := by unfold primitive; positivity
  calc
    |primitive (B+x)-primitive x-primitive B| =
        |(2/3)*(a^3-b^3)-primitive x| := by
      congr 1
      change (2/3)*a^3-primitive x-(2/3)*b^3 = _
      ring
    _ ≤ |(2/3)*(a^3-b^3)| + |primitive x| := abs_sub _ _
    _ ≤ _ := by
      rw [abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (2/3:ℝ)), abs_of_nonneg hNonneg]
      change (2/3)*|a^3-b^3| + primitive x ≤ ((10/3)*|x|+primitive x)*b
      have hTail := mul_le_mul_of_nonneg_left hb1 hNonneg
      nlinarith only [hCube,hTail]


/-- The clipped quadratic disagreement volume has a positive order-three-halves leading
term and a square-root remainder for each fixed normalized cutoff. -/
theorem growing_model_mass :
    let read (input : ℝ × ℝ × ℝ × ℝ × ℝ × ℝ) :=
      let (B,A,G,a,k,ell) := input
      modelMass B A G a k ell
    ∀ {A G a k ell : ℝ}, 0 < A → 0 < G → 0 < a → 0 < k →
      ∃ B₀ > 0, ∃ C ≥ 0, ∀ B ≥ B₀,
        |read (B,A,G,a,k,ell) - (16*k*(Real.sqrt (2*a))^3/(3*G*Real.sqrt A))*(Real.sqrt B)^3| ≤
          C*Real.sqrt B := by
  intro read A G a k ell hA hG ha hk
  let c := A/(2*a)
  let g := G/(2*a)
  let s := k/g
  let shift := ell/(2*a)+g*s^2
  let offset := shift-g*s^2
  let K := 8*s/Real.sqrt c
  let err (x : ℝ) := (10/3)*|x|+primitive x
  have hc : 0 < c := by dsimp [c]; positivity
  have hg : 0 < g := by dsimp [g]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  let B₀ : ℝ := max 1 (max (2*s) (max |shift| (max |offset| (max (2/c) (8/g)))))
  let C := K * max (err offset) (err shift)
  have hB₀ : 0 < B₀ := lt_of_lt_of_le zero_lt_one (le_max_left ..)
  have hErr (x : ℝ) : 0 ≤ err x := by dsimp [err,primitive]; positivity
  have hC : 0 ≤ C := mul_nonneg hK ((hErr offset).trans (le_max_left ..))
  refine ⟨B₀,hB₀,C,hC,?_⟩
  intro B hB
  change |modelMass B A G a k ell - _| ≤ _
  have hBpos : 0 < B := hB₀.trans_le hB
  have hBounds : 1 ≤ B ∧ 2*s ≤ B ∧ |shift| ≤ B ∧ |offset| ≤ B ∧ 2/c ≤ B ∧ 8/g ≤ B := by
    simpa only [B₀,max_le_iff] using hB
  rcases hBounds with ⟨h1,hsB,hshift,hoffset,hcB,hgB⟩
  have hVolume : modelMass B A G a k ell = volume.real (heightGate B c g shift s ∆ heightGate B c g shift (-s)) :=
    modelMass_eq_translated_volume hBpos hA hG ha
      (by change |s| ≤ B/2; rw [abs_of_pos hs]; linarith only [hsB])
      ((le_abs_self shift).trans hshift) (by simpa only [mul_comm B] using (div_le_iff₀ hc).mp hcB)
      (by simpa only [mul_comm B] using (div_le_iff₀ hg).mp hgB)
  obtain ⟨hLo,hHi⟩ := height_mass_bounds (shift:=shift) hBpos.le hc hg hs.le
  change K * (∫ v in (0:ℝ)..B, Real.sqrt (v+offset)) ≤ _ at hLo
  change _ ≤ K * (∫ v in (0:ℝ)..B, Real.sqrt (v+shift)) at hHi
  rw [← hVolume] at hLo hHi
  have hCoeff : K*primitive B = (16*k*(Real.sqrt (2*a))^3/(3*G*Real.sqrt A))*(Real.sqrt B)^3 := by
    dsimp [K,primitive,c,s,g]
    rw [Real.sqrt_div' _ (by positivity : 0 ≤ 2*a)]
    have hSqrt : (Real.sqrt (2*a))^2 = 2*a := Real.sq_sqrt (by positivity)
    have hnG : G ≠ 0 := hG.ne'
    have hna : a ≠ 0 := ha.ne'
    have hnA : Real.sqrt A ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
    have hnS : Real.sqrt (2*a) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hCube : (Real.sqrt (2*a))^3 = (Real.sqrt (2*a))*(2*a) := by
      calc
        _ = Real.sqrt (2*a) * (Real.sqrt (2*a))^2 := by ring
        _ = _ := by rw [hSqrt]
    rw [hCube]
    field_simp
    ring
  rw [← hCoeff,abs_le]
  have hLo' := (abs_le.mp (shifted_sqrt_integral_error h1 hoffset)).1
  have hHi' := (abs_le.mp (shifted_sqrt_integral_error h1 hshift)).2
  change -(err offset * Real.sqrt B) ≤ (∫ v in (0:ℝ)..B, Real.sqrt (v+offset))-primitive B at hLo'
  change (∫ v in (0:ℝ)..B, Real.sqrt (v+shift))-primitive B ≤ err shift*Real.sqrt B at hHi'
  have hLo'' := mul_le_mul_of_nonneg_left hLo' hK
  have hHi'' := mul_le_mul_of_nonneg_left hHi' hK
  have hb := Real.sqrt_nonneg B
  have hEL : K * (err offset*Real.sqrt B) ≤ C*Real.sqrt B := by
    dsimp [C]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_left ..) hb) hK
  have hEU : K * (err shift*Real.sqrt B) ≤ C*Real.sqrt B := by
    dsimp [C]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (le_max_right ..) hb) hK
  constructor <;> nlinarith only [hLo,hHi,hLo'',hHi'',hEL,hEU]

end D5.S3.Analytic.ShiftedXiPoisson.AnchoredSampling.Curvature.MovingCapWeakGap.ContactFace.ReflectedGrowingBoxVolume
