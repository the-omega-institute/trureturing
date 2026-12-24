/- GID: D5/S3/Geometry/ProbabilityTransport/JointContactMean
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointContactMean
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: A common time mean of signed contact densities characterizes attainment. -/

import D5.S3.Geometry.ProbabilityTransport.JointMomentAttainment
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Attainment from a common time mean on the contact levels -/

namespace CostTransport.JointContactMean

open MeasureTheory JointMomentAttainment

/-- A nonnegative unit density with integrable time product carried by a level of a readout. -/
structure ContactDensity (Q : Measure ℝ) (R : ℝ → ℝ) (r : ℝ) (p : ℝ → ℝ) : Prop where
  integrable : Integrable p Q
  timeIntegrable : Integrable (fun w => p w * w) Q
  nonneg : ∀ᵐ w ∂Q, 0 ≤ p w
  unit : (∫ w, p w ∂Q) = 1
  contact : ∀ᵐ w ∂Q, 0 < p w → R w = r

private theorem pos_time_integrable (Q : Measure ℝ) (u : ℝ → ℝ)
    (hu : Integrable u Q) (huw : Integrable (fun w => u w * w) Q) :
    Integrable (fun w => max (u w) 0 * w) Q := by
  refine huw.mono (hu.pos_part.aestronglyMeasurable.mul
    continuous_id.aestronglyMeasurable) ?_
  filter_upwards with w
  simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right (u w) 0)]
  exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) (abs_nonneg _)

private theorem contact_pairing (Q : Measure ℝ) (F p : ℝ → ℝ) (a b r : ℝ)
    (hp : ContactDensity Q (fun w => F w - (a + b*w)) r p) :
    Integrable (fun w => p w * F w) Q ∧
      (∫ w, p w * F w ∂Q) = (a+r) + b*(∫ w, p w * w ∂Q) := by
  have hPoint : (fun w => p w * F w) =ᵐ[Q] fun w => (a+r)*p w + b*(p w*w) := by
    filter_upwards [hp.nonneg, hp.contact] with w hw hc
    rcases hw.eq_or_lt with hzero | hpos
    · simp [show p w = 0 from hzero.symm]
    · have hF := hc hpos
      have hRw : F w = a + b*w + r := by linarith
      rw [hRw]
      ring
  have h1 := hp.integrable.const_mul (a+r)
  have h2 := hp.timeIntegrable.const_mul b
  refine ⟨(h1.add h2).congr hPoint.symm, ?_⟩
  rw [integral_congr_ae hPoint, integral_add h1 h2]
  simp [integral_const_mul, hp.unit]

/-- Equality at the affine upper bound is possible exactly when the two signed contact
levels support unit densities with a common time mean. -/
theorem exists_attainer_iff_common_mean (Q : Measure ℝ) (F : ℝ → ℝ) {a b d ρ : ℝ}
    (hd : 0 < d) (hρ : 0 < ρ) (hFit : ∀ᵐ w ∂Q, |F w - (a + b*w)| ≤ d) :
    (∃ u : ℝ → ℝ, Integrable u Q ∧ Integrable (fun w => u w*w) Q ∧
      Integrable (fun w => u w*F w) Q ∧ (∫ w, u w ∂Q) = 0 ∧
      (∫ w, u w*w ∂Q) = 0 ∧ (∫ w, |u w| ∂Q) ≤ ρ ∧
      (∫ w, u w*F w ∂Q) = ρ*d) ↔
    ∃ p n : ℝ → ℝ, ContactDensity Q (fun w => F w-(a+b*w)) d p ∧
      ContactDensity Q (fun w => F w-(a+b*w)) (-d) n ∧
      (∫ w, p w*w ∂Q) = ∫ w, n w*w ∂Q := by
  let c : ℝ := ρ/2
  have hc : 0 < c := by dsimp [c]; positivity
  constructor
  · rintro ⟨u,hu,huw,huF,h0,h1,hcst,hE⟩
    have hContact := (pairing_eq_budget_mul_iff Q F u hd hu huw huF hFit h0 h1 hcst).mp hE
    let P : ℝ → ℝ := fun w => max (u w) 0
    let N : ℝ → ℝ := fun w => max (-u w) 0
    have hP : Integrable P Q := hu.pos_part
    have hN : Integrable N Q := hu.neg.pos_part
    have hPW : Integrable (fun w => P w*w) Q := pos_time_integrable Q u hu huw
    have hNW : Integrable (fun w => N w*w) Q :=
      pos_time_integrable Q (-u) hu.neg (by
        convert huw.neg using 1
        funext w
        simp)
    have hIntP : (∫ w, P w ∂Q) = c := by
      have h := integral_abs_eq_two_mul_integral_posPart_sub_integral hu
      rw [hContact.1, h0, sub_zero] at h
      dsimp [c, P]
      simp only [PosPart.posPart] at h
      linarith
    have hIntN : (∫ w, N w ∂Q) = c := by
      have h := integral_abs_eq_two_mul_integral_negPart_add_integral hu
      rw [hContact.1, h0, add_zero] at h
      dsimp [c, N]
      simp only [NegPart.negPart] at h
      linarith
    have hParts (w : ℝ) : P w - N w = u w := by
      dsimp [P,N]
      rcases le_total 0 (u w) with hh | hh
      · rw [max_eq_left hh, max_eq_right (neg_nonpos.mpr hh), sub_zero]
      · rw [max_eq_right hh, max_eq_left (neg_nonneg.mpr hh), zero_sub, neg_neg]
    have hMean : (∫ w, P w*w ∂Q) = ∫ w, N w*w ∂Q := by
      have hPoint : (fun w => P w*w - N w*w) = fun w => u w*w := by
        funext w
        rw [← sub_mul, hParts]
      have h := integral_sub hPW hNW
      rw [hPoint, h1] at h
      linarith
    refine ⟨fun w => P w / c, fun w => N w / c, ?_, ?_, ?_⟩
    · refine ⟨hP.div_const c, ?_, ?_, ?_, ?_⟩
      · simpa only [div_mul_eq_mul_div] using hPW.div_const c
      · filter_upwards with w using div_nonneg (le_max_right _ _) hc.le
      · rw [integral_div, hIntP, div_self hc.ne']
      · filter_upwards [hContact.2] with w hw hpos
        apply hw.1
        have hPpos : 0 < P w := by simpa using (lt_div_iff₀ hc).mp hpos
        by_contra! hh
        simp [P, max_eq_right hh] at hPpos
    · refine ⟨hN.div_const c, ?_, ?_, ?_, ?_⟩
      · simpa only [div_mul_eq_mul_div] using hNW.div_const c
      · filter_upwards with w using div_nonneg (le_max_right _ _) hc.le
      · rw [integral_div, hIntN, div_self hc.ne']
      · filter_upwards [hContact.2] with w hw hpos
        apply hw.2
        have hNpos : 0 < N w := by simpa using (lt_div_iff₀ hc).mp hpos
        by_contra! hh
        simp [N, max_eq_right (neg_nonpos.mpr hh)] at hNpos
    · simp only [div_mul_eq_mul_div, integral_div, hMean]
  · rintro ⟨p,n,hp,hn,hMean⟩
    have hpF := contact_pairing Q F p a b d hp
    have hnF := contact_pairing Q F n a b (-d) hn
    let u : ℝ → ℝ := fun w => c*(p w-n w)
    have hu : Integrable u Q := (hp.integrable.sub hn.integrable).const_mul c
    have hW : (fun w => u w*w) = fun w => c*(p w*w - n w*w) := by funext w; dsimp [u]; ring
    have hF : (fun w => u w*F w) = fun w => c*(p w*F w - n w*F w) := by
      funext w
      dsimp [u]
      ring
    refine ⟨u,hu,hW ▸ (hp.timeIntegrable.sub hn.timeIntegrable).const_mul c,
      hF ▸ (hpF.1.sub hnF.1).const_mul c,?_,?_,?_,?_⟩
    · simp [u, integral_const_mul, integral_sub hp.integrable hn.integrable, hp.unit, hn.unit]
    · rw [hW, integral_const_mul, integral_sub hp.timeIntegrable hn.timeIntegrable, hMean]
      simp
    · have hUp : (fun w => |u w|) ≤ᵐ[Q] (fun w => c*(p w+n w)) := by
        filter_upwards [hp.nonneg, hn.nonneg] with w hpw hnw
        rw [show |u w| = c*|p w-n w| by simp [u, abs_mul, abs_of_nonneg hc.le]]
        exact mul_le_mul_of_nonneg_left
          (by simpa [abs_of_nonneg hpw, abs_of_nonneg hnw] using abs_sub_le (p w) (0:ℝ) (n w))
          hc.le
      have hSum := (hp.integrable.add hn.integrable).const_mul c
      have h := integral_mono_ae hu.abs hSum hUp
      simp only [Pi.add_apply] at h
      rw [integral_const_mul, integral_add hp.integrable hn.integrable, hp.unit, hn.unit] at h
      dsimp [c] at h
      linarith
    · rw [hF, integral_const_mul, integral_sub hpF.1 hnF.1, hpF.2, hnF.2, hMean]
      dsimp [c]
      ring

end CostTransport.JointContactMean
