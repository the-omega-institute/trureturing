/- GID: D5/S3/Geometry/ProbabilityTransport/JointCappedContacts
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointCappedContacts
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: A baseline cap on negative contact densities characterizes nonnegative attainment. -/

import D5.S3.Geometry.ProbabilityTransport.JointContactMean
import Batteries.Tactic.OpenPrivate

/-! # Attainment with a nonnegative baseline under two moment constraints -/

namespace CostTransport.JointCappedContacts

open MeasureTheory JointMomentAttainment JointContactMean
open private CostTransport.JointContactMean.pos_time_integrable
  CostTransport.JointContactMean.contact_pairing
  from D5.S3.Geometry.ProbabilityTransport.JointContactMean

/-- Attainment under nonnegativity is equivalent to matching contact means with
the removed density bounded by the baseline. -/
theorem exists_nonnegative_attainer_iff_capped_common_mean
    (Q : Measure ℝ) (F h : ℝ → ℝ) {a b d ρ : ℝ}
    (hh : ∀ᵐ w ∂Q, 0 ≤ h w) (hd : 0 < d) (hρ : 0 < ρ)
    (hFit : ∀ᵐ w ∂Q, |F w - (a + b*w)| ≤ d) :
    (∃ u : ℝ → ℝ, Integrable u Q ∧ Integrable (fun w => u w*w) Q ∧
      Integrable (fun w => u w*F w) Q ∧ (∫ w, u w ∂Q) = 0 ∧
      (∫ w, u w*w ∂Q) = 0 ∧ (∫ w, |u w| ∂Q) ≤ ρ ∧
      (∫ w, u w*F w ∂Q) = ρ*d ∧ (∀ᵐ w ∂Q, 0 ≤ h w+u w)) ↔
    ∃ p n : ℝ → ℝ, ContactDensity Q (fun w => F w-(a+b*w)) d p ∧
      ContactDensity Q (fun w => F w-(a+b*w)) (-d) n ∧
      ((∫ w, p w*w ∂Q) = ∫ w, n w*w ∂Q) ∧ (∀ᵐ w ∂Q, (ρ/2)*n w ≤ h w) := by
  let c : ℝ := ρ/2
  have hc : 0 < c := by dsimp [c]; positivity
  constructor
  · rintro ⟨u,hu,huw,huF,h0,h1,hcst,hE,hPos⟩
    have hContact := (pairing_eq_budget_mul_iff Q F u hd hu huw huF hFit h0 h1 hcst).mp hE
    let P : ℝ → ℝ := fun w => max (u w) 0
    let N : ℝ → ℝ := fun w => max (-u w) 0
    have hP : Integrable P Q := hu.pos_part
    have hN : Integrable N Q := hu.neg.pos_part
    have hPW : Integrable (fun w => P w*w) Q :=
      CostTransport.JointContactMean.pos_time_integrable Q u hu huw
    have hNW : Integrable (fun w => N w*w) Q :=
      CostTransport.JointContactMean.pos_time_integrable Q (-u) hu.neg (by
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
    refine ⟨fun w => P w / c, fun w => N w / c, ?_, ?_, ?_, ?_⟩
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
    · filter_upwards [hh, hPos] with w hBase hPerturbed
      change c * (N w / c) ≤ h w
      rw [mul_div_cancel₀ _ hc.ne']
      exact max_le (by linarith) hBase
  · rintro ⟨p,n,hp,hn,hMean,hCap⟩
    have hpF := CostTransport.JointContactMean.contact_pairing Q F p a b d hp
    have hnF := CostTransport.JointContactMean.contact_pairing Q F n a b (-d) hn
    let u : ℝ → ℝ := fun w => c*(p w-n w)
    have hu : Integrable u Q := (hp.integrable.sub hn.integrable).const_mul c
    have hW : (fun w => u w*w) = fun w => c*(p w*w - n w*w) := by funext w; dsimp [u]; ring
    have hF : (fun w => u w*F w) = fun w => c*(p w*F w - n w*F w) := by
      funext w
      dsimp [u]
      ring
    refine ⟨u,hu,hW ▸ (hp.timeIntegrable.sub hn.timeIntegrable).const_mul c,
      hF ▸ (hpF.1.sub hnF.1).const_mul c,?_,?_,?_,?_,?_⟩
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

    · filter_upwards [hp.nonneg, hCap] with w hpw hCapw
      change c * n w ≤ h w at hCapw
      change 0 ≤ h w + c * (p w - n w)
      have hpUp : 0 ≤ c * p w := mul_nonneg hc.le hpw
      linarith

end CostTransport.JointCappedContacts
