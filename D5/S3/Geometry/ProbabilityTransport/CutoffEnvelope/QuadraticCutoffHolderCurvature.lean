/- GID: D5/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffHolderCurvature
   generality: I
   mirror-B: D5/B/S3/Geometry/ProbabilityTransport/CutoffEnvelope/QuadraticCutoffHolderCurvature
   mirror-E: none(waiver:noncomputational-measure-optimization)
   anchors: []
   utility: none
   digest: Realize bounded curvature cluster intervals with sub-Lipschitz cutoff profiles. -/

import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.DyadicHolderCurvaturePulseProfile
import D5.S3.Geometry.ProbabilityTransport.CutoffEnvelope.QuadraticCutoffCurvatureCluster

/-! Ordinary curvature of a fixed-budget cap with a symmetric Hölder profile. -/

namespace CostTransport.CutoffEnvelope

open CostTransport.JointCappedZeroMoments Filter MeasureTheory Set
open scoped Topology

set_option autoImplicit false

private theorem primitive_rate_of_holder_error {g : ℝ → ℝ} {α A : ℝ}
    (hα : 0 < α) (hα1 : α < 1)
    (herr : ∀ t > 0, |rightPrimitive g t - t ^ 2 / 2| ≤ A * t ^ (1 + α⁻¹)) :
    Tendsto (fun t => rightPrimitive g t / t ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
  let γ := α⁻¹ - 1
  have hγ : 0 < γ := by
    dsimp [γ]
    rw [sub_pos, ← one_div, lt_div_iff₀ hα, one_mul]
    exact hα1
  have hid : Tendsto (fun t : ℝ => t) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hsmall := (hid.rpow_const_nhds_zero hγ).const_mul A
  rw [mul_zero] at hsmall
  have hdom : ∀ᶠ t : ℝ in 𝓝[>] 0, ‖rightPrimitive g t / t ^ 2 - 1 / 2‖ ≤ A * t ^ γ := by
    filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
    have ht2 : 0 < t ^ 2 := pow_pos ht _
    rw [Real.norm_eq_abs, show rightPrimitive g t / t ^ 2 - 1 / 2 =
      (rightPrimitive g t - t ^ 2 / 2) / t ^ 2 by field_simp [ht.ne']]
    rw [abs_div, abs_of_pos ht2, div_le_iff₀ ht2]
    refine (herr t ht).trans_eq ?_
    have he : (1 + α⁻¹ : ℝ) = γ + 2 := by dsimp [γ]; ring
    rw [he, Real.rpow_add ht, show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast, mul_assoc]
  have h := (squeeze_zero_norm' hdom hsmall).add_const (1 / 2)
  rw [zero_add] at h
  exact h.congr' (.of_forall fun t => sub_add_cancel _ _)

/-- Below the Lipschitz endpoint, a single symmetric Hölder cap realizes each
admitted bounded curvature cluster interval at its own fixed cutoff budget. -/
theorem quadratic_cutoff_holder_cluster_realization {α : ℝ} (hα : 0 < α) (hα1 : α < 1) :
    let budget := fun f : ℝ → ℝ => ∫ x in (0 : ℝ)..1, f x
    let H := fun (f : ℝ → ℝ) (hf : Continuous f) =>
      envelope (Icc (-1 : ℝ) 1) (fun x => -x ^ 2) (densityCap hf) (budget f)
    let Q := fun (f : ℝ → ℝ) (hf : Continuous f) (b : ℝ) =>
      H f hf 1 + (∫ x in (0 : ℝ)..1, x * f x) * (b - 1) + budget f / 4 * (b ^ 2 - 1)
    let K := fun (f : ℝ → ℝ) (hf : Continuous f) (s : ℝ) =>
      (deriv (deriv (H f hf)) (1 - s) - budget f / 2) / s
    let qualifies := fun (f : ℝ → ℝ) (hf : Continuous f) =>
      (∀ x, 0 ≤ f x) ∧
      (∃ δ > 0, ∀ t ∈ Ioo 0 δ, 0 < f (-1 + t) ∧ 0 < f t) ∧
      Tendsto (fun t : ℝ => (∫ x in (-1 : ℝ)..(-1 + t), f x) / t ^ 2)
        (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun t : ℝ => (∫ x in (0 : ℝ)..t, f x) / t ^ 2)
        (𝓝[>] 0) (𝓝 (1 / 2)) ∧
      Tendsto (fun s : ℝ => (H f hf (1 - s) - Q f hf (1 - s)) / s ^ 3)
        (𝓝[>] 0) (𝓝 (1 / 24)) ∧
      (∃ l u : ℝ, ∀ᶠ s in 𝓝[>] 0, l ≤ K f hf s ∧ K f hf s ≤ u)
    (∀ l u : ℝ, 0 ≤ l → l ≤ 1 / 4 → 1 / 4 ≤ u →
      ∃ (f : ℝ → ℝ) (hf : Continuous f),
        qualifies f hf ∧
        (densityCap hf : Measure ℝ).real (Ioc 0 1) = budget f ∧
        ContDiffAt ℝ 2 (H f hf) 1 ∧ HasDerivAt (deriv (H f hf)) (budget f / 2) 1 ∧
        (∀ b ∈ Ico (1 : ℝ) 2, H f hf b = Q f hf b) ∧
        (∀ t ∈ Ioo (0 : ℝ) (1 / 2), f (-1 + t) = f t) ∧
        (∀ x ∈ Icc (0 : ℝ) (1 / 2), ∀ y ∈ Icc (0 : ℝ) (1 / 2),
          |f (-1 + x) - f (-1 + y)| ≤ (1 + 32 * u * (8 : ℝ) ^ α) * |x - y| ^ α ∧
          |f x - f y| ≤ (1 + 32 * u * (8 : ℝ) ^ α) * |x - y| ^ α) ∧
        (∀ s ∈ Ioo (0 : ℝ) 1,
          (densityCap hf : Measure ℝ).real (Ico (-1) (-1 + s / 2) ∪ Ioc (s / 2) 1) = budget f ∧
          DifferentiableAt ℝ (H f hf) (1 - s) ∧
          DifferentiableAt ℝ (deriv (H f hf)) (1 - s)) ∧
        (∃ A ≥ 0, ∀ t ∈ Ioo (0 : ℝ) (1 / 2),
          |(∫ x in (-1 : ℝ)..(-1 + t), f x) - t ^ 2 / 2| ≤ A * t ^ (1 + α⁻¹) ∧
          |(∫ x in (0 : ℝ)..t, f x) - t ^ 2 / 2| ≤ A * t ^ (1 + α⁻¹)) ∧
        {z | MapClusterPt z (𝓝[>] (0 : ℝ)) (K f hf)} = Icc l u) := by
  dsimp only
  intro l u hl0 hl hu
  obtain ⟨g, k, hg, hzero, hpos, hform, hk, herr, hReg, hcluster⟩ :=
    DyadicHolderPulse.dyadic_holder_curvature_pulse_profile hl0 hl hu hα hα1
  let f := symmetricDensity g
  have harg : Continuous (fun x : ℝ => min |x + 1| |x|) :=
    ((continuous_id.add continuous_const).abs.min continuous_id.abs)
  have hf : Continuous f := hg.comp harg
  have hnonneg (t : ℝ) (ht : 0 ≤ t) : 0 ≤ g t := by
    rcases ht.eq_or_lt with rfl | h
    · exact hzero.ge
    · exact (hpos t h).le
  have hn : ∀ x, 0 ≤ f x := fun x => hnonneg _ (le_min (abs_nonneg _) (abs_nonneg _))
  have hnear : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo 0 (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have hrate := primitive_rate_of_holder_error (g := g) hα hα1 herr
  have hleft : Tendsto (fun t => leftPrimitive f t / t ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    apply hrate.congr'
    filter_upwards [hnear] with t ht
    rw [(symmetric_primitives g ⟨ht.1.le, ht.2.le⟩).1]
  have hright : Tendsto (fun t => rightPrimitive f t / t ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
    apply hrate.congr'
    filter_upwards [hnear] with t ht
    rw [(symmetric_primitives g ⟨ht.1.le, ht.2.le⟩).2]
  have hsymm (t : ℝ) (ht : t ∈ Ioo 0 (1 / 2)) : f (-1 + t) = f t := by
    dsimp only [f]
    rw [symmetric_at_left g ⟨ht.1.le, ht.2.le⟩, symmetric_at_right g ht.1.le]
  have hosc (s : ℝ) (hs : s ∈ Ioo 0 1) :
      (densityCap hf : Measure ℝ).real (Ico (-1) (-1 + s / 2) ∪ Ioc (s / 2) 1) =
        baselineBudget f ∧
      DifferentiableAt ℝ (cutoffEnvelope hf) (1 - s) ∧
      DifferentiableAt ℝ (deriv (cutoffEnvelope hf)) (1 - s) ∧
      curvatureExcess hf s = k (s / 2) := by
    let t := s / 2
    have ht : t ∈ Ioo 0 (1 / 2) := by dsimp [t]; exact ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hord : -1 + t < t := by linarith
    have hq : t < 1 := by linarith [ht.2]
    have hR : f t = g t := symmetric_at_right g ht.1.le
    have hL : f (-1 + t) = g t := (hsymm t ht).trans hR
    have hgpos : 0 < g t := hpos t ht.1
    have hposR : 0 < f t := hR.symm ▸ hgpos
    have hm : leftPrimitive f t = rightPrimitive f t :=
      (symmetric_primitives g ⟨ht.1.le, ht.2.le⟩).1.trans
        (symmetric_primitives g ⟨ht.1.le, ht.2.le⟩).2.symm
    have hleft : -1 < -1 + t := by linarith [ht.1]
    have hcenter : (-1 + t) + t = -(1 - s) := by dsimp [t]; ring
    have hmass := matched_tail_budget hf hn ht.1.le hord.le hq.le hm
    have hfirst := derivativeAtTwoTails (densityCap_supp hf) hleft hord hq hcenter hmass
    obtain ⟨_, _, _, _, _, _, _, hsecond⟩ :=
      interiorCurvatureNonneg hf hn hleft hord hq hposR hcenter hmass
    change HasDerivAt (deriv (cutoffEnvelope hf)) _ (1 - s) at hsecond
    refine ⟨hmass, hfirst.differentiableAt, hsecond.differentiableAt, ?_⟩
    rw [curvatureExcess, hsecond.deriv, add_sub_cancel_left, hL, hR]
    have hgEq : g t = 4 * t * k t := hform t
    have hsep : t - (-1 + t) = 1 := by ring
    rw [hsep, one_mul, show g t + g t = 2 * g t by ring, mul_div_mul_right _ _ hgpos.ne']
    rw [hgEq]
    dsimp [t]
    field_simp [hs.1.ne']
    ring
  have hsmall : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo 0 1 := Ioo_mem_nhdsGT zero_lt_one
  have heq : curvatureExcess hf =ᶠ[𝓝[>] (0 : ℝ)] fun s => k (s / 2) :=
    hsmall.mono fun s hs => (hosc s hs).2.2.2
  have hKcluster : {z | MapClusterPt z (𝓝[>] (0 : ℝ)) (curvatureExcess hf)} = Icc l u := by
    ext z
    change MapClusterPt z (𝓝[>] (0 : ℝ)) (curvatureExcess hf) ↔ z ∈ Icc l u
    rw [heq.mapClusterPt_iff, ← hcluster]
    change ClusterPt z (map (k ∘ fun s : ℝ => s / 2) (𝓝[>] 0)) ↔
      ClusterPt z (map k (𝓝[>] 0))
    rw [← map_map, map_half_nhdsGT]
  have hAnchor : ContDiffAt ℝ 2 (cutoffEnvelope hf) 1 ∧
      HasDerivAt (deriv (cutoffEnvelope hf)) (baselineBudget f / 2) 1 := by
    have hzeroR : f 0 = 0 := (symmetric_at_right g le_rfl).trans hzero
    have h := quadratic_cutoff_boundary_smoothness hf.continuousOn (fun x _ => hn x)
      (C := densityCap hf) rfl (r := 0) (B := baselineBudget f)
      ⟨by norm_num, by norm_num⟩ (budget_readout hf hn)
    have hp : f (-1) * f 0 = 0 := by rw [hzeroR, mul_zero]
    exact ⟨by simpa only [sub_zero, cutoffEnvelope] using h.1.mpr hp,
      by simpa only [sub_zero, cutoffEnvelope] using h.2 hp⟩
  refine ⟨f, hf, ⟨hn, ⟨1 / 2, by norm_num, ?_⟩, hleft, hright,
    symmetric_cubic_rate hg hf rfl hn hrate, ⟨l, u, ?_⟩⟩, budget_readout hf hn,
    hAnchor.1, hAnchor.2, baseline_agrees hf hn, hsymm, ?_, ?_, ?_, hKcluster⟩
  · intro t ht
    have hR : f t = g t := symmetric_at_right g ht.1.le
    rw [hsymm t ht, hR]
    have hgt := hpos t ht.1
    exact ⟨hgt, hgt⟩
  · change ∀ᶠ s in 𝓝[>] (0 : ℝ), l ≤ curvatureExcess hf s ∧ curvatureExcess hf s ≤ u
    filter_upwards [heq] with s hs
    rw [hs]
    exact hk (s / 2)
  · intro x hx y hy
    have hreg := hReg x ⟨hx.1, by linarith [hx.2]⟩ y ⟨hy.1, by linarith [hy.2]⟩
    change |symmetricDensity g (-1 + x) - symmetricDensity g (-1 + y)| ≤ _ ∧
      |symmetricDensity g x - symmetricDensity g y| ≤ _
    rw [symmetric_at_left g hx, symmetric_at_left g hy,
      symmetric_at_right g hx.1, symmetric_at_right g hy.1]
    exact ⟨hreg, hreg⟩
  · intro s hs
    exact ⟨(hosc s hs).1, (hosc s hs).2.1, (hosc s hs).2.2.1⟩
  · have hA : 0 ≤ (2 * u) * (4 / 3) * (8 / 7 : ℝ) ^ 2 * (8 / 7 : ℝ) ^ (α⁻¹ - 1) := by
      have hu0 : 0 ≤ u := (by norm_num : (0 : ℝ) ≤ 1 / 4).trans hu
      positivity
    refine ⟨_, hA, ?_⟩
    intro t ht
    change |leftPrimitive f t - t ^ 2 / 2| ≤ _ ∧ |rightPrimitive f t - t ^ 2 / 2| ≤ _
    have hp := symmetric_primitives g ⟨ht.1.le, ht.2.le⟩
    rw [hp.1, hp.2]
    exact ⟨herr t ht.1, herr t ht.1⟩

end CostTransport.CutoffEnvelope
