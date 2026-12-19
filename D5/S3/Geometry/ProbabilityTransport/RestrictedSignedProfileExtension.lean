/- GID: D5/S3/Geometry/ProbabilityTransport/RestrictedSignedProfileExtension
   generality: G
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/RestrictedSignedProfileExtension
   mirror-E: none(waiver:noncomputational-measure-construction)
   anchors: []
   utility: none
   digest: Exact feasibility and optimal complement mass for extending a bounded signed profile. -/

import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Exact extension capacity of a restricted signed profile -/

open MeasureTheory Set Filter

noncomputable section

namespace CostTransport.RestrictedSignedProfileExtension

variable {X : Type*} [MeasurableSpace X]

private theorem balance_constant {b Δ d : ℝ} (hb : 0 ≤ b) (hΔ : 0 ≤ Δ)
    (h : |d| ≤ Δ * b) :
    ∃ c : ℝ, |c| ≤ Δ ∧ b * c = -d ∧ b * max c 0 = max (-d) 0 := by
  rcases hb.eq_or_lt with hb0 | hbpos
  · have hd : d = 0 := abs_eq_zero.mp (le_antisymm (by simpa [← hb0] using h) (abs_nonneg _))
    exact ⟨0, by simpa using hΔ, by simp [hd], by simp [hd]⟩
  · let c := -d / b
    have heq : b * c = -d := by dsimp [c]; field_simp
    refine ⟨c, ?_, heq, ?_⟩
    · rw [show c = -d / b from rfl, abs_div, abs_neg, abs_of_pos hbpos]
      exact (div_le_iff₀ hbpos).2 h
    · rcases le_total 0 c with hc | hc
      · rw [max_eq_left hc, heq, max_eq_left]
        rw [← heq]
        exact mul_nonneg hb hc
      · rw [max_eq_right hc, mul_zero, max_eq_right]
        rw [← heq]
        exact mul_nonpos_of_nonneg_of_nonpos hb hc

private theorem restricted_pos_neg_sub {P : Measure X} {h : X → ℝ}
    (hi : Integrable h P) :
    (∫ x, h x ∂P) = (∫ x, max (h x) 0 ∂P) - ∫ x, max (-h x) 0 ∂P := by
  simpa only [Real.coe_toNNReal'] using integral_eq_integral_pos_part_sub_integral_neg_part hi

/-- The window masses and complement capacity characterize extension. A constant
on the complement attains the smallest possible global positive mass. -/
theorem extension_characterization
    (P : Measure X) [IsProbabilityMeasure P] (S : Set X) (hS : MeasurableSet S)
    (h : X → ℝ) (hm : Measurable h) {Δ m : ℝ} (hΔ : 0 ≤ Δ)
    (hcap : ∀ᵐ x ∂P.restrict S, |h x| ≤ Δ) :
    let p := ∫ x in S, max (h x) 0 ∂P
    let n := ∫ x in S, max (-h x) 0 ∂P
    let feasible := fun g : X → ℝ =>
      Measurable g ∧ g =ᵐ[P.restrict S] h ∧
        (∫ x, g x ∂P) = 0 ∧ (∀ᵐ x ∂P, |g x| ≤ Δ) ∧
        (∫ x, max (g x) 0 ∂P) ≤ m
    ((∃ g, feasible g) ↔ max p n ≤ m ∧ |p - n| ≤ Δ * P.real Sᶜ) ∧
      (max p n ≤ m ∧ |p - n| ≤ Δ * P.real Sᶜ →
        ∃ g c, feasible g ∧ (∀ x ∉ S, g x = c) ∧ (∫ x, max (g x) 0 ∂P) = max p n) := by
  let p := ∫ x in S, max (h x) 0 ∂P
  let n := ∫ x in S, max (-h x) 0 ∂P
  let b := P.real Sᶜ
  let feasible := fun g : X → ℝ =>
    Measurable g ∧ g =ᵐ[P.restrict S] h ∧
      (∫ x, g x ∂P) = 0 ∧ (∀ᵐ x ∂P, |g x| ≤ Δ) ∧
      (∫ x, max (g x) 0 ∂P) ≤ m
  change ((∃ g, feasible g) ↔ max p n ≤ m ∧ |p - n| ≤ Δ * b) ∧ _
  have hi : Integrable h (P.restrict S) := Integrable.of_bound hm.aestronglyMeasurable Δ
      (by simpa only [Real.norm_eq_abs] using hcap)
  have hd : (∫ x in S, h x ∂P) = p - n := restricted_pos_neg_sub hi
  suffices build : max p n ≤ m ∧ |p - n| ≤ Δ * b →
      ∃ g c, feasible g ∧ (∀ x ∉ S, g x = c) ∧ (∫ x, max (g x) 0 ∂P) = max p n by
    refine ⟨⟨?_, fun h => ?_⟩, build⟩
    · rintro ⟨g, hg, heq, hzero, hbound, hbudget⟩
      have hgi : Integrable g P := Integrable.of_bound hg.aestronglyMeasurable Δ
        (by simpa only [Real.norm_eq_abs] using hbound)
      have hposEq : (∫ x in S, max (g x) 0 ∂P) = p :=
        integral_congr_ae (heq.mono fun x hx => by simp only [hx])
      have hnegEq : (∫ x in S, max (-g x) 0 ∂P) = n :=
        integral_congr_ae (heq.mono fun x hx => by simp only [hx])
      have hpos : (∫ x in S, max (g x) 0 ∂P) + (∫ x in Sᶜ, max (g x) 0 ∂P) =
          ∫ x, max (g x) 0 ∂P := integral_add_compl hS (hgi.sup (integrable_const 0))
      have hneg : (∫ x in S, max (-g x) 0 ∂P) + (∫ x in Sᶜ, max (-g x) 0 ∂P) =
          ∫ x, max (-g x) 0 ∂P := integral_add_compl hS (hgi.neg.sup (integrable_const 0))
      have hposNonneg : 0 ≤ ∫ x in Sᶜ, max (g x) 0 ∂P :=
        integral_nonneg fun _ => le_max_right _ _
      have hnegNonneg : 0 ≤ ∫ x in Sᶜ, max (-g x) 0 ∂P :=
        integral_nonneg fun _ => le_max_right _ _
      have htotal := restricted_pos_neg_sub hgi
      rw [hzero] at htotal
      rw [hposEq] at hpos
      rw [hnegEq] at hneg
      have hbalance := integral_add_compl hS hgi
      rw [integral_congr_ae heq, hd, hzero] at hbalance
      refine ⟨max_le (by linarith) (by linarith), ?_⟩
      have hout := norm_integral_le_of_norm_le_const
        (ae_restrict_of_ae (by simpa only [Real.norm_eq_abs] using hbound) :
          ∀ᵐ x ∂P.restrict Sᶜ, ‖g x‖ ≤ Δ)
      rw [Real.norm_eq_abs, measureReal_restrict_apply_univ] at hout
      rwa [show (∫ x in Sᶜ, g x ∂P) = -(p - n) by linarith, abs_neg] at hout
    · obtain ⟨g, _, hg, _, _⟩ := build h
      exact ⟨g, hg⟩
  rintro ⟨hbudget, hcapacity⟩
  obtain ⟨c, hc, hcmean, hcpos⟩ := balance_constant (measureReal_nonneg (μ := P)) hΔ hcapacity
  classical
  let g : X → ℝ := S.piecewise h (fun _ => c)
  have hg : Measurable g := hm.piecewise hS measurable_const
  have hgin : g =ᵐ[P.restrict S] h :=
    (ae_restrict_mem hS).mono fun x hx => piecewise_eq_of_mem S h _ hx
  have hgout : g =ᵐ[P.restrict Sᶜ] (fun _ => c) :=
    (ae_restrict_mem hS.compl).mono fun x hx => piecewise_eq_of_notMem S h _ hx
  have hbound : ∀ᵐ x ∂P, |g x| ≤ Δ := by
    have hinside : ∀ᵐ x ∂P.restrict S, |g x| ≤ Δ := by
      filter_upwards [hgin, hcap] with x hgx hhx
      simpa only [hgx] using hhx
    have houtside : ∀ᵐ x ∂P.restrict Sᶜ, |g x| ≤ Δ :=
      hgout.mono fun x hx => by simpa only [hx] using hc
    have hin := (ae_restrict_iff' hS).1 hinside
    have hout := (ae_restrict_iff' hS.compl).1 houtside
    filter_upwards [hin, hout] with x hx hy
    exact if hs : x ∈ S then hx hs else hy hs
  have hgi : Integrable g P := Integrable.of_bound hg.aestronglyMeasurable Δ
    (by simpa only [Real.norm_eq_abs] using hbound)
  have hzero : (∫ x, g x ∂P) = 0 := by
    rw [← integral_add_compl hS hgi, integral_congr_ae hgin, hd, integral_congr_ae hgout,
      setIntegral_const, smul_eq_mul, hcmean, add_neg_cancel]
  have hpos : Integrable (fun x => max (g x) 0) P := hgi.sup (integrable_const 0)
  have hin : (∫ x in S, max (g x) 0 ∂P) = p :=
    integral_congr_ae (hgin.mono fun x hx => by simp only [hx])
  have hout : (∫ x in Sᶜ, max (g x) 0 ∂P) = b * max c 0 := by
    rw [integral_congr_ae (hgout.mono fun x hx => by simp only [hx] :
      (fun x => max (g x) 0) =ᵐ[P.restrict Sᶜ] fun _ => max c 0),
      setIntegral_const, smul_eq_mul]
  have hmin : (∫ x, max (g x) 0 ∂P) = max p n := by
    rw [← integral_add_compl hS hpos, hin, hout, hcpos, add_max, add_zero, neg_sub]
    rw [add_sub_cancel]
    exact max_comm _ _
  exact ⟨g, c, ⟨hg, hgin, hzero, hbound, hmin.trans_le hbudget⟩,
    fun x hx => piecewise_eq_of_notMem S h _ hx, hmin⟩

end CostTransport.RestrictedSignedProfileExtension
