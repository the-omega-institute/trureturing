/- GID: D5/S3/Geometry/ProbabilityTransport/JointGlobalFit
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/JointGlobalFit
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: The support-triple test is equivalent to the global two-moment pairing bound. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Geometry.ProbabilityTransport.JointMomentTripleLoss
import D5.S3.Geometry.ProbabilityTransport.JointMomentLocalization
import Mathlib.Topology.Compactness.Compact

/-! # A sharp global bound from ordered support triples -/

namespace CostTransport.JointGlobalFit

open Set MeasureTheory
open CostTransport.JointMomentLocalization

open private CostTransport.JointMomentTripleLoss.affine_fit_iff_triples
  from D5.S3.Geometry.ProbabilityTransport.JointMomentTripleLoss

private theorem affine_of_triples (F : ℝ → ℝ) (S : Set ℝ) {d : ℝ} (hd : 0 ≤ d)
    (hT : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, x < y → y < z →
      |(z-y)*F x - (z-x)*F y + (y-x)*F z| ≤ 2*d*(z-x)) :
    ∃ a b : ℝ, ∀ x ∈ S, |F x - (a+b*x)| ≤ d := by
  classical
  by_cases hTwo : ∃ x ∈ S, ∃ y ∈ S, x ≠ y
  · obtain ⟨x,hx,y,hy,hxy⟩ := hTwo
    let low := Icc (F x-d) (F x+d)
    let high := Icc (F y-d) (F y+d)
    let slope (p : ℝ × ℝ) : ℝ := (p.2-p.1)/(y-x)
    let fromValues (p : ℝ × ℝ) : ℝ × ℝ := (p.1-slope p*x,slope p)
    have hCompact : IsCompact (fromValues '' (low ×ˢ high)) :=
      (isCompact_Icc.prod isCompact_Icc).image (by dsimp [fromValues, slope]; fun_prop)
    let strips (w : S) : Set (ℝ × ℝ) := {p | |F w - (p.1+p.2*w)| ≤ d}
    have hClosed (w : S) : IsClosed (strips w) := by
      exact isClosed_le (by fun_prop : Continuous (fun p : ℝ × ℝ => |F w-(p.1+p.2*w)|))
        continuous_const
    have hFinite (T : Finset S) :
        ((fromValues '' (low ×ˢ high)) ∩ ⋂ w ∈ T, strips w).Nonempty := by
      let sites : Finset ℝ := insert x (insert y (T.image Subtype.val))
      have hSites (w : ℝ) (hw : w ∈ sites) : w ∈ S := by
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hx
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact hy
        obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hw
        exact a.property
      obtain ⟨a,b,hFit⟩ := (CostTransport.JointMomentTripleLoss.affine_fit_iff_triples F sites hd).mpr
        (fun i hi j hj k hk hij hjk =>
          hT i (hSites i hi) j (hSites j hj) k (hSites k hk) hij hjk)
      refine ⟨(a,b), ⟨(a+b*x,a+b*y), ?_, ?_⟩, ?_⟩
      · have hX := abs_le.mp (hFit x (Finset.mem_insert_self ..))
        have hY := abs_le.mp (hFit y (Finset.mem_insert_of_mem (Finset.mem_insert_self ..)))
        exact ⟨⟨by linarith [hX.2], by linarith [hX.1]⟩,
          ⟨by linarith [hY.2], by linarith [hY.1]⟩⟩
      · have hb : slope (a+b*x,a+b*y) = b := by
          dsimp [slope]
          apply (div_eq_iff (sub_ne_zero.mpr hxy.symm)).mpr
          ring
        dsimp [fromValues]
        rw [hb]
        simp
      · refine mem_iInter.mpr (fun w => mem_iInter.mpr (fun hw => ?_))
        exact hFit w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image.mpr ⟨w,hw,rfl⟩)))
    obtain ⟨p,_,hp⟩ := hCompact.inter_iInter_nonempty strips hClosed hFinite
    exact ⟨p.1,p.2,fun w hw => mem_iInter.mp hp ⟨w,hw⟩⟩
  · by_cases hEmpty : S.Nonempty
    · obtain ⟨x,hx⟩ := hEmpty
      refine ⟨F x,0,fun w hw => ?_⟩
      have hxw : w = x := by
        by_contra hne
        exact hTwo ⟨w,hw,x,hx,hne⟩
      simpa [hxw] using hd
    · exact ⟨0,0,fun w hw => (hEmpty ⟨w,hw⟩).elim⟩

/-- Every budget-feasible density has pairing at most the prescribed loss exactly when
every ordered support triple satisfies the same half-interpolation tolerance. -/
theorem all_pairings_le_iff_triples (Q : Measure ℝ) [IsFiniteMeasure Q] (F : ℝ → ℝ) (hF : Continuous F)
    {d ρ : ℝ} (hd : 0 ≤ d) (hρ : 0 < ρ) :
    (∀ u : ℝ → ℝ, Integrable u Q → Integrable (fun w => u w*w) Q →
      Integrable (fun w => u w*F w) Q → (∫ w, u w ∂Q) = 0 →
      (∫ w, u w*w ∂Q) = 0 → (∫ w, |u w| ∂Q) ≤ ρ →
      (∫ w, u w*F w ∂Q) ≤ ρ*d) ↔
    ∀ x ∈ Q.support, ∀ y ∈ Q.support, ∀ z ∈ Q.support, x < y → y < z →
      |(z-y)*F x - (z-x)*F y + (y-x)*F z| ≤ 2*d*(z-x) := by
  constructor
  · intro h x hx y hy z hz hxy hyz
    by_contra! hTooLarge
    obtain ⟨u,hu,huw,huF,h0,h1,hCost,hLoss⟩ :=
      exists_two_moment_pairing_gt Q F hF hx hy hz hxy hyz hρ hTooLarge
    exact (not_lt_of_ge (h u hu huw huF h0 h1 hCost)) hLoss
  · intro h u hu huw huF h0 h1 hCost
    obtain ⟨a,b,hFit⟩ := affine_of_triples F Q.support hd h
    let R : ℝ → ℝ := fun w => F w - (a+b*w)
    have hAffine := (hu.const_mul a).add (huw.const_mul b)
    have hRewrite : (fun w => u w*R w) =
        fun w => u w*F w - (a*u w+b*(u w*w)) := by
      funext w
      dsimp [R]
      ring
    have hUR : Integrable (fun w => u w*R w) Q := by
      rw [hRewrite]
      exact huF.sub hAffine
    have hPair : (∫ w, u w*R w ∂Q) = ∫ w, u w*F w ∂Q := by
      have hSub :
          (∫ w, u w*F w - (a*u w+b*(u w*w)) ∂Q) =
            (∫ w, u w*F w ∂Q) - ∫ w, a*u w+b*(u w*w) ∂Q := by
        simpa only [Pi.add_apply] using integral_sub huF hAffine
      rw [hRewrite, hSub, integral_add (hu.const_mul a) (huw.const_mul b)]
      simp [integral_const_mul,h0,h1]
    have hPoint : (fun w => u w*R w) ≤ᵐ[Q] (fun w => |u w| * d) := by
      filter_upwards [Measure.support_mem_ae (μ := Q)] with w hw
      calc
        _ ≤ |u w*R w| := le_abs_self _
        _ = |u w| * |R w| := abs_mul _ _
        _ ≤ |u w| * d := mul_le_mul_of_nonneg_left (hFit w hw) (abs_nonneg _)
    have hInt := integral_mono_ae hUR (hu.abs.mul_const d) hPoint
    rw [hPair, integral_mul_const] at hInt
    exact hInt.trans (mul_le_mul_of_nonneg_right hCost hd)

end CostTransport.JointGlobalFit
