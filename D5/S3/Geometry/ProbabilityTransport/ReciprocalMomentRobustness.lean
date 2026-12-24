/- GID: D5/S3/Geometry/ProbabilityTransport/ReciprocalMomentRobustness
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/ReciprocalMomentRobustness
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Conservation of the reciprocal moment makes half the essential oscillation the sharp loss per unit of error. -/

import D5.S3.Geometry.ProbabilityTransport.CarrierResidualRobustness

/-! # Residual robustness under reciprocal-moment conservation -/

namespace CostTransport.ReciprocalMomentRobustness

open MeasureTheory Set Filter
open scoped ENNReal Classical
open CostTransport.SignedResidualTailCheck (reciprocal_integrable)
open CostTransport.CarrierResidualRobustness (concentrate correction_add correction_sub)
open CostTransport.ReciprocalMomentCorrection (correction)

private theorem centered_pairing_le
    {μ : Measure ℝ} {f x : ℝ → ℝ} {lo hi ρ : ℝ}
    (hf : Measurable f) (hx : Integrable x μ)
    (hfBounds : ∀ᵐ w ∂μ, lo ≤ f w ∧ f w ≤ hi) (hlohi : lo ≤ hi)
    (hzero : ∫ w, x w ∂μ = 0) (hbudget : (∫ w, |x w| ∂μ) ≤ ρ) :
    (∫ w, x w * f w ∂μ) ≤ (ρ / 2) * (hi - lo) := by
  let mid := (lo + hi) / 2
  let half := (hi - lo) / 2
  have hhalf : 0 ≤ half := by dsimp [half]; linarith
  have hmid : ∀ᵐ w ∂μ, |f w - mid| ≤ half := hfBounds.mono fun w ⟨hl, hu⟩ =>
    abs_le.mpr ⟨by dsimp [mid, half]; linarith, by dsimp [mid, half]; linarith⟩
  have hshift : Integrable (fun w => x w * (f w - mid)) μ :=
    hx.mul_bdd (c := half) (hf.sub measurable_const).aestronglyMeasurable
      (by simpa [Real.norm_eq_abs] using hmid)
  have hxf : Integrable (fun w => x w * f w) μ := by
    convert hshift.add (hx.mul_const mid) using 1
    ext w
    simp only [Pi.add_apply]
    ring
  have hEq : (∫ w, x w * (f w - mid) ∂μ) = ∫ w, x w * f w ∂μ := by
    simp_rw [mul_sub]
    rw [integral_sub hxf (hx.mul_const mid), integral_mul_const, hzero, zero_mul, sub_zero]
  rw [← hEq]
  calc
    _ ≤ ∫ w, |x w| * half ∂μ := by
      refine integral_mono_ae hshift (hx.abs.mul_const half) (hmid.mono fun w hw => ?_)
      exact (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hw (abs_nonneg _))
    _ = (∫ w, |x w| ∂μ) * half := integral_mul_const _ _
    _ ≤ ρ * half := mul_le_mul_of_nonneg_right hbudget hhalf
    _ = _ := by dsimp [half]; ring

private theorem essential_pairing_le
    {μ : Measure ℝ} [NeZero μ] {f x : ℝ → ℝ} {lo hi ρ : ℝ}
    (hf : Measurable f) (hx : Integrable x μ) (hfBounds : ∀ w, lo ≤ f w ∧ f w ≤ hi)
    (hzero : ∫ w, x w ∂μ = 0) (hbudget : (∫ w, |x w| ∂μ) ≤ ρ) :
    (∫ w, x w * f w ∂μ) ≤ (ρ / 2) * (essSup f μ - essInf f μ) := by
  have hLo := Filter.Eventually.of_forall (f := ae μ) fun w => (hfBounds w).1
  have hHi := Filter.Eventually.of_forall (f := ae μ) fun w => (hfBounds w).2
  have hLower := ae_essInf_le (isBoundedUnder_of_eventually_ge hLo)
  have hUpper := ae_le_essSup (isBoundedUnder_of_eventually_le hHi)
  have hBounds := hLower.and hUpper
  obtain ⟨w, hw⟩ := hBounds.exists
  exact centered_pairing_le hf hx hBounds (hw.1.trans hw.2) hzero hbudget

private theorem pairing_witness (Q : Measure ℝ) [IsFiniteMeasure Q]
    (f : ℝ → ℝ) (hf : Measurable f) {c lo hi β B : ℝ}
    (hc : 0 < c) (hQ : ∀ᵐ w ∂Q, c ≤ w) (hβ : 0 ≤ β)
    (hF : ∀ w, |f w| ≤ B)
    (hLo : 0 < Q {w | f w < lo}) (hHi : 0 < Q {w | hi < f w}) :
    ∃ e : ℝ → ℝ, Integrable e Q ∧ (∫ w, e w / w ∂Q) = 0 ∧
      (∫ w, |e w / w| ∂Q) ≤ 2 * β ∧
      β * (hi - lo) ≤ ∫ w, (e w / w) * f w ∂Q := by
  obtain ⟨p, hpI, hpPos, hpSupp, hpBudget⟩ :=
    concentrate Q (measurableSet_lt measurable_const hf) hHi hc hQ hβ
  obtain ⟨n, hnI, hnPos, hnSupp, hnBudget⟩ :=
    concentrate Q (measurableSet_lt hf measurable_const) hLo hc hQ hβ
  let u (w : ℝ) := p w / w
  let v (w : ℝ) := n w / w
  have huI : Integrable u Q := reciprocal_integrable Q p hpI hc hQ
  have hvI : Integrable v Q := reciprocal_integrable Q n hnI hc hQ
  have huPos : 0 ≤ᵐ[Q] u := hQ.mono fun w hw => div_nonneg (hpPos w) (hc.trans_le hw).le
  have hvPos : 0 ≤ᵐ[Q] v := hQ.mono fun w hw => div_nonneg (hnPos w) (hc.trans_le hw).le
  have huB : ∫ w, u w ∂Q = β := by
    rw [← hpBudget]
    exact integral_congr_ae (huPos.mono fun _ hw => (abs_of_nonneg hw).symm)
  have hvB : ∫ w, v w ∂Q = β := by
    rw [← hnBudget]
    exact integral_congr_ae (hvPos.mono fun _ hw => (abs_of_nonneg hw).symm)
  have huF : Integrable (fun w => u w * f w) Q :=
    huI.mul_bdd (c := B) hf.aestronglyMeasurable (Eventually.of_forall fun w => by simpa using hF w)
  have hvF : Integrable (fun w => v w * f w) Q :=
    hvI.mul_bdd (c := B) hf.aestronglyMeasurable (Eventually.of_forall fun w => by simpa using hF w)
  have huUpper : β * hi ≤ ∫ w, u w * f w ∂Q := by
    rw [← huB, ← integral_mul_const]
    refine integral_mono_ae (huI.mul_const _) huF (huPos.mono fun w hw => ?_)
    by_cases h : w ∈ {w | hi < f w}
    · exact mul_le_mul_of_nonneg_left (le_of_lt h) hw
    · simp [u, hpSupp w h]
  have hvLower : (∫ w, v w * f w ∂Q) ≤ β * lo := by
    rw [← hvB, ← integral_mul_const]
    refine integral_mono_ae hvF (hvI.mul_const _) (hvPos.mono fun w hw => ?_)
    by_cases h : w ∈ {w | f w < lo}
    · exact mul_le_mul_of_nonneg_left (le_of_lt h) hw
    · simp [v, hnSupp w h]
  refine ⟨p - n, hpI.sub hnI, ?_, ?_, ?_⟩
  · simp only [Pi.sub_apply, sub_div]
    rw [integral_sub huI hvI, huB, hvB, sub_self]
  · simp only [Pi.sub_apply, sub_div]
    calc
      _ ≤ ∫ w, |u w| + |v w| ∂Q :=
        integral_mono (huI.sub hvI).abs (huI.abs.add hvI.abs) (fun w => by simpa using abs_sub_le (u w) 0 (v w))
      _ = _ := by rw [integral_add huI.abs hvI.abs, hpBudget, hnBudget]; ring
  · simp only [Pi.sub_apply, sub_div, sub_mul]
    rw [integral_sub huF hvF]
    linarith

private theorem sharp_balanced_pairing (Q : Measure ℝ) [IsFiniteMeasure Q] [NeZero Q]
    (f : ℝ → ℝ) (hf : Measurable f) {B c ρ D : ℝ} (hF : ∀ w, |f w| ≤ B)
    (hc : 0 < c) (hQ : ∀ᵐ w ∂Q, c ≤ w) (hρ : 0 ≤ ρ) :
    (∀ e : ℝ → ℝ, Integrable e Q → (∫ w, e w / w ∂Q) = 0 →
      (∫ w, |e w / w| ∂Q) ≤ ρ → (∫ w, (e w / w) * f w ∂Q) ≤ D) ↔
      (ρ / 2) * (essSup f Q - essInf f Q) ≤ D := by
  have hfBounds (w : ℝ) : -B ≤ f w ∧ f w ≤ B := abs_le.mp (hF w)
  refine ⟨?_, fun h e he hz hb => ?_⟩
  · intro h
    have hD : 0 ≤ D := by simpa using h (fun _ => 0) (integrable_const _) (by simp) (by simpa using hρ)
    by_contra! hbad
    have hp : 0 < ρ / 2 := by
      by_contra! hn
      have hzero : ρ / 2 = 0 := le_antisymm hn (by positivity)
      rw [hzero, zero_mul] at hbad
      exact not_lt_of_ge hD hbad
    let m := essInf f Q
    let M := essSup f Q
    change D < (ρ / 2) * (M-m) at hbad
    have hgap : D / (ρ / 2) < M-m := (div_lt_iff₀ hp).2 (by linarith)
    let ε := (M - m - D / (ρ/2)) / 4
    have hε : 0 < ε := by dsimp [ε]; linarith
    have hlo : 0 < Q {w | f w < m+ε} := by
      by_contra! hnull
      have hzero : Q {w | f w < m+ε} = 0 := le_antisymm hnull bot_le
      have hAE : ∀ᵐ w ∂Q, m+ε ≤ f w :=
        ae_iff.mpr (by simpa only [not_le] using hzero)
      have ht := le_essInf_of_ae_le (m+ε) hAE
        (isCoboundedUnder_ge_of_le _ (fun w => (hfBounds w).2))
      change m+ε ≤ m at ht
      linarith
    have hhi : 0 < Q {w | M-ε < f w} := by
      by_contra! hnull
      have hzero : Q {w | M-ε < f w} = 0 := le_antisymm hnull bot_le
      have hAE : ∀ᵐ w ∂Q, f w ≤ M-ε :=
        ae_iff.mpr (by simpa only [not_le] using hzero)
      have ht := essSup_le_of_ae_le (M-ε) hAE
        (isCoboundedUnder_le_of_le _ (fun w => (hfBounds w).1))
      change M ≤ M-ε at ht
      linarith
    obtain ⟨e, hei, hez, heb, heF⟩ := pairing_witness Q f hf hc hQ hp.le hF hlo hhi
    have hbound := heF.trans (h e hei hez (heb.trans (by linarith)))
    have hsmall : (M-ε) - (m+ε) ≤ D / (ρ/2) :=
      (le_div_iff₀ hp).2 (by linarith)
    dsimp [ε] at hsmall
    linarith
  · exact (essential_pairing_le hf (reciprocal_integrable Q e he hc hQ) hfBounds hz hb).trans h

/-- Under zero reciprocal moment, the largest possible loss of each residual gap is
half the essential oscillation of the hinge difference times the error budget. -/
theorem stable_iff_balanced_gap (Q : Measure ℝ) [IsFiniteMeasure Q] (g : ℝ → ℝ) (hg : Integrable g Q)
    {c l q r ρ : ℝ} (hc : 0 < c) (hcl : c ≤ l) (hQ : ∀ᵐ w ∂Q, c ≤ w)
    (hq : q ∈ Icc l r) (hρ : 0 ≤ ρ) :
    (∀ e : ℝ → ℝ, Integrable e Q → (∫ w, e w / w ∂Q) = 0 →
      (∫ w, |e w / w| ∂Q) ≤ ρ → IsMinOn (correction Q (g + e)) (Icc l r) q) ↔
    ∀ t ∈ Icc l r,
      let F (w : ℝ) := max (w - q) 0 - max (w - t) 0
      (ρ / 2) * (if Q = 0 then 0 else essSup F Q - essInf F Q) ≤
        correction Q g t - correction Q g q := by
  classical
  by_cases hQz : Q = 0
  · subst Q
    simp [correction, IsMinOn, IsMinFilter]
  let : NeZero Q := ⟨hQz⟩
  have hpos := hQ.mono fun _ hw => hc.trans_le hw
  have hqpos := hc.le.trans (hcl.trans hq.1)
  have difference (e : ℝ → ℝ) (he : Integrable e Q) (t : ℝ) (ht : t ∈ Icc l r) :
      correction Q (g + e) q ≤ correction Q (g + e) t ↔
        (∫ w, (e w / w) * (max (w - q) 0 - max (w - t) 0) ∂Q) ≤
          correction Q g t - correction Q g q := by
    have htpos := hc.le.trans (hcl.trans ht.1)
    rw [correction_add Q g e hg he hpos hqpos, correction_add Q g e hg he hpos htpos,
      ← correction_sub Q e he hpos hqpos htpos]
    constructor <;> intro h <;> linarith
  have tests (t : ℝ) : Measurable (fun w : ℝ => max (w - q) 0 - max (w - t) 0) ∧
      ∀ w : ℝ, |max (w - q) 0 - max (w - t) 0| ≤ |t - q| := by
    constructor
    · fun_prop
    · intro w
      simpa only [show w-q-(w-t) = t-q by ring] using abs_max_sub_max_le_abs (w-q) (w-t) 0
  simp only [ite_eq_right hQz]
  constructor
  · intro h t ht
    exact (sharp_balanced_pairing Q _ (tests t).1 (tests t).2 hc hQ hρ).mp
      (fun e he hz hb => (difference e he t ht).mp (h e he hz hb ht))
  · intro h e he hz hb t ht
    exact (difference e he t ht).mpr
      ((sharp_balanced_pairing Q _ (tests t).1 (tests t).2 hc hQ hρ).mpr (h t ht) e he hz hb)

end CostTransport.ReciprocalMomentRobustness
