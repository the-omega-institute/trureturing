/- GID: D5/S3/Analysis/MixedDerivativePairing
   generality: G
   mirror-B: none(waiver:covered-by-null-diamond-de-sitter-kernel-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Mixed derivative pairings and continuous kernel recovery from zero-mass probes. -/

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Topology.Order.ProjIcc
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic

/-!
Omega original.

Mixed derivative pairing against product tests with vanishing endpoint values.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff

namespace Omega

set_option maxHeartbeats 500000 in
-- Elaborating the two product integrals requires additional reduction.
/-- A sum of separate coordinate functions vanishes when paired against the mixed derivative
of a product test whose factors vanish at both endpoints of the interval. -/
theorem integral_separate_mul_deriv_product_eq_zero {a b : ℝ} {A B : ℝ → ℂ} {F G : ℝ → ℝ}
    (hab : a ≤ b) (hA : ContinuousOn A (Icc a b)) (hB : ContinuousOn B (Icc a b))
    (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hFa : F a = 0) (hFb : F b = 0) (hGa : G a = 0) (hGb : G b = 0) :
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    ∫ z : ℝ × ℝ, (A z.1 + B z.2) * ((deriv F z.1 : ℝ) : ℂ) *
      ((deriv G z.2 : ℝ) : ℂ) ∂μ.prod μ = 0 := by
  let μ := (volume : Measure ℝ).restrict (Ioc a b)
  have hderiv {f : ℝ → ℝ} (hf : ContDiff ℝ 1 f) (hfa : f a = 0) (hfb : f b = 0) :
      Continuous (fun x => ((deriv f x : ℝ) : ℂ)) ∧ ∫ x : ℝ, ((deriv f x : ℝ) : ℂ) ∂μ = 0 := by
    have hcont : Continuous (deriv f) := hf.continuous_deriv (by norm_num)
    have he : (∫ y in a..b, deriv f y) = 0 := by
      rw [intervalIntegral.integral_deriv_eq_sub (fun x _ => hf.differentiable (by norm_num) x)
        hcont.continuousOn.intervalIntegrable, hfa, hfb, sub_self]
    refine ⟨Complex.continuous_ofReal.comp hcont, ?_⟩
    rw [integral_complex_ofReal]
    change ((↑(∫ x in Ioc a b, deriv f x : ℝ)) : ℂ) = 0
    rw [← intervalIntegral.integral_of_le hab, he, Complex.ofReal_zero]
  obtain ⟨hFc, hF0⟩ := hderiv hF hFa hFb
  obtain ⟨hGc, hG0⟩ := hderiv hG hGa hGb
  have hint {f : ℝ → ℂ} (hf : ContinuousOn f (Icc a b)) : Integrable f μ :=
    (hf.integrableOn_compact isCompact_Icc).mono_set Ioc_subset_Icc_self
  have h1 := (hint (hA.mul hFc.continuousOn)).mul_prod (hint hGc.continuousOn)
  have h2 := (hint hFc.continuousOn).mul_prod (hint (hB.mul hGc.continuousOn))
  change Integrable (fun z : ℝ × ℝ => A z.1 * ↑(deriv F z.1) * ↑(deriv G z.2)) (μ.prod μ)
    at h1
  change Integrable (fun z : ℝ × ℝ => ↑(deriv F z.1) * (B z.2 * ↑(deriv G z.2))) (μ.prod μ)
    at h2
  calc
    _ = ∫ z : ℝ × ℝ, A z.1 * ((deriv F z.1 : ℝ) : ℂ) * ((deriv G z.2 : ℝ) : ℂ) +
        ((deriv F z.1 : ℝ) : ℂ) * (B z.2 * ((deriv G z.2 : ℝ) : ℂ)) ∂μ.prod μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun z => by ring
    _ = 0 := by
      rw [integral_add h1 h2,
        integral_prod_mul (μ := μ) (ν := μ) (fun x => A x * ↑(deriv F x)) (fun x => ↑(deriv G x)),
        integral_prod_mul (μ := μ) (ν := μ) (fun x => ↑(deriv F x)) (fun x => B x * ↑(deriv G x)),
        hF0, hG0, mul_zero, zero_mul, add_zero]

/-- A kernel on a coordinate domain with an almost-everywhere separable expression has
zero mixed pairing on a compact subinterval. -/
theorem integral_mul_deriv_product_eq_zero_of_ae_separate
    {a b : ℝ} {s : Set ℝ} {K : ℝ × ℝ → ℂ} {A B : ℝ → ℂ} {F G : ℝ → ℝ}
    (hab : a ≤ b) (hs : Ioc a b ⊆ s) (hA : ContinuousOn A (Icc a b))
    (hB : ContinuousOn B (Icc a b)) (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (hFa : F a = 0) (hFb : F b = 0) (hGa : G a = 0) (hGb : G b = 0)
    (hsep : let ν := (volume : Measure ℝ).restrict s
      ∀ᵐ z ∂ν.prod ν, K z = A z.1 + B z.2) :
    let μ := (volume : Measure ℝ).restrict (Ioc a b)
    ∫ z : ℝ × ℝ, K z * ((deriv F z.1 : ℝ) : ℂ) * ((deriv G z.2 : ℝ) : ℂ) ∂μ.prod μ = 0 := by
  have hm := Measure.restrict_mono_set (volume : Measure ℝ) hs
  refine (integral_congr_ae ((hsep.filter_mono (ae_mono (Measure.prod_mono hm hm))).mono
    fun z hz => by rw [hz])).trans ?_
  exact integral_separate_mul_deriv_product_eq_zero hab hA hB hF hG hFa hFb hGa hGb

section ZeroMassConverse

open Function Metric


private theorem mixedBumpIntegrable {K : ℝ × ℝ → ℝ} (hK : Continuous K)
    {x y : ℝ} (f : ContDiffBump x) (g : ContDiffBump y) :
    Integrable (fun z : ℝ × ℝ => K z * (f.normed volume z.1 * g.normed volume z.2)) := by
  have hs : HasCompactSupport (fun z : ℝ × ℝ => f.normed volume z.1 * g.normed volume z.2) := by
    apply HasCompactSupport.of_support_subset_isCompact
      ((isCompact_closedBall x f.rOut).prod (isCompact_closedBall y g.rOut))
    intro z hz
    have hz₁ : z.1 ∈ support (f.normed volume) :=
      left_ne_zero_of_mul (show f.normed volume z.1 * g.normed volume z.2 ≠ 0 from hz)
    have hz₂ : z.2 ∈ support (g.normed volume) :=
      right_ne_zero_of_mul (show f.normed volume z.1 * g.normed volume z.2 ≠ 0 from hz)
    rw [f.support_normed_eq] at hz₁
    rw [g.support_normed_eq] at hz₂
    exact ⟨ball_subset_closedBall hz₁, ball_subset_closedBall hz₂⟩
  have hc : Continuous (fun z : ℝ × ℝ => f.normed volume z.1 * g.normed volume z.2) :=
    (f.continuous_normed.comp continuous_fst).mul (g.continuous_normed.comp continuous_snd)
  exact (hK.mul hc).integrable_of_hasCompactSupport hs.mul_left

private theorem mixedBumpIntegral {K : ℝ × ℝ → ℝ} (hK : Continuous K)
    {x y ε ρ : ℝ} (hρ : 0 < ρ)
    (hnear : ∀ z, dist z (x, y) < ρ → |K z - K (x, y)| ≤ ε) :
    ∃ I : ℝ, I = ∫ z, K z * ((⟨ρ / 2, ρ, by positivity, by linarith⟩ :
      ContDiffBump x).normed volume z.1 * (⟨ρ / 2, ρ, by positivity, by linarith⟩ :
      ContDiffBump y).normed volume z.2) ∧ |I - K (x, y)| ≤ ε := by
  let bx : ContDiffBump x := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  let by' : ContDiffBump y := ⟨ρ / 2, ρ, by positivity, by linarith⟩
  let m : ℝ × ℝ → ℝ := fun z => bx.normed volume z.1 * by'.normed volume z.2
  have hm_pos (z : ℝ × ℝ) : 0 ≤ m z := mul_nonneg (bx.nonneg_normed _) (by'.nonneg_normed _)
  have hm_int : ∫ z, m z = 1 := by
    rw [Measure.volume_eq_prod]
    change (∫ z, bx.normed volume z.1 * by'.normed volume z.2 ∂volume.prod volume) = 1
    rw [integral_prod_mul, bx.integral_normed, by'.integral_normed, one_mul]
  have hKm : Integrable (fun z => K z * m z) := mixedBumpIntegrable hK bx by'
  have hc (c : ℝ) : Integrable (fun z => c * m z) :=
    mixedBumpIntegrable continuous_const bx by'
  have hpoint (z : ℝ × ℝ) :
      (K (x,y) - ε) * m z ≤ K z * m z ∧ K z * m z ≤ (K (x,y) + ε) * m z := by
    by_cases hz : m z = 0
    · simp [hz]
    have hz₁ : z.1 ∈ support (bx.normed volume) :=
      left_ne_zero_of_mul (show bx.normed volume z.1 * by'.normed volume z.2 ≠ 0 from hz)
    have hz₂ : z.2 ∈ support (by'.normed volume) :=
      right_ne_zero_of_mul (show bx.normed volume z.1 * by'.normed volume z.2 ≠ 0 from hz)
    rw [bx.support_normed_eq] at hz₁
    rw [by'.support_normed_eq] at hz₂
    have hzdist : dist z (x, y) < ρ := by
      rw [Prod.dist_eq, max_lt_iff]
      exact ⟨hz₁, hz₂⟩
    have hh := abs_le.mp (hnear z hzdist)
    exact ⟨mul_le_mul_of_nonneg_right (by linarith [hh.1]) (hm_pos _),
      mul_le_mul_of_nonneg_right (by linarith [hh.2]) (hm_pos _)⟩
  refine ⟨∫ z, K z * m z, rfl, abs_le.mpr ⟨?_, ?_⟩⟩
  · have h := integral_mono (hc (K (x,y) - ε)) hKm (fun z => (hpoint z).1)
    rw [integral_const_mul, hm_int, mul_one] at h
    linarith
  · have h := integral_mono hKm (hc (K (x,y) + ε)) (fun z => (hpoint z).2)
    rw [integral_const_mul, hm_int, mul_one] at h
    linarith


private def normalizedBump (x ρ : ℝ) (hρ : 0 < ρ) : ContDiffBump x :=
  ⟨ρ / 2, ρ, by positivity, by linarith⟩

private theorem normalizedBumpDifference {a b x x' ρ : ℝ} (hρ : 0 < ρ)
    (hx : closedBall x ρ ⊆ Ioo a b) (hx' : closedBall x' ρ ⊆ Ioo a b) :
    let f := (normalizedBump x ρ hρ).normed volume - (normalizedBump x' ρ hρ).normed volume
    ContDiff ℝ ∞ f ∧ tsupport f ⊆ Ioo a b ∧ ∫ r, f r = 0 := by
  let p := normalizedBump x ρ hρ
  let q := normalizedBump x' ρ hρ
  change ContDiff ℝ ∞ (p.normed volume - q.normed volume) ∧
    tsupport (p.normed volume - q.normed volume) ⊆ Ioo a b ∧
    (∫ r, p.normed volume r - q.normed volume r) = 0
  refine ⟨p.contDiff_normed.sub q.contDiff_normed, ?_, ?_⟩
  · apply (tsupport_sub _ _).trans
    rw [p.tsupport_normed_eq, q.tsupport_normed_eq]
    exact union_subset hx hx'
  · rw [integral_sub p.integrable_normed q.integrable_normed, p.integral_normed, q.integral_normed,
      sub_self]

private theorem mixedDifferenceInterior {a b c d : ℝ} {K : ℝ × ℝ → ℝ}
    (hK : Continuous K)
    (hzero : ∀ f g : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      tsupport f ⊆ Ioo a b → tsupport g ⊆ Ioo c d →
      (∫ x, f x) = 0 → (∫ y, g y) = 0 →
      (∫ z : ℝ × ℝ, K z * (f z.1 * g z.2)) = 0)
    {x x' y y' : ℝ} (hx : x ∈ Ioo a b) (hx' : x' ∈ Ioo a b)
    (hy : y ∈ Ioo c d) (hy' : y' ∈ Ioo c d) :
    K (x, y) - K (x', y) - K (x, y') + K (x', y') = 0 := by
  by_contra hne
  let D := K (x, y) - K (x', y) - K (x, y') + K (x', y')
  let ε := |D| / 8
  have hD : 0 < |D| := abs_pos.mpr hne
  have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨r₁, hr₁, hp₁⟩ := Metric.continuousAt_iff.mp (hK.continuousAt (x := (x, y))) ε hε
  obtain ⟨r₂, hr₂, hp₂⟩ := Metric.continuousAt_iff.mp (hK.continuousAt (x := (x', y))) ε hε
  obtain ⟨r₃, hr₃, hp₃⟩ := Metric.continuousAt_iff.mp (hK.continuousAt (x := (x, y'))) ε hε
  obtain ⟨r₄, hr₄, hp₄⟩ := Metric.continuousAt_iff.mp (hK.continuousAt (x := (x', y'))) ε hε
  obtain ⟨sx, hsx, hbx⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hx)
  obtain ⟨sx', hsx', hbx'⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hx')
  obtain ⟨sy, hsy, hby⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hy)
  obtain ⟨sy', hsy', hby'⟩ := Metric.mem_nhds_iff.mp (isOpen_Ioo.mem_nhds hy')
  let ρ := min (min (min r₁ r₂) (min r₃ r₄)) (min (min sx sx') (min sy sy')) / 2
  have hρ : 0 < ρ := by dsimp [ρ]; positivity
  have hsmall : ρ < r₁ ∧ ρ < r₂ ∧ ρ < r₃ ∧ ρ < r₄ ∧
      ρ < sx ∧ ρ < sx' ∧ ρ < sy ∧ ρ < sy' := by
    have h₁ := min_le_left r₁ r₂
    have h₂ := min_le_right r₁ r₂
    have h₃ := min_le_left r₃ r₄
    have h₄ := min_le_right r₃ r₄
    have h₅ := min_le_left sx sx'
    have h₆ := min_le_right sx sx'
    have h₇ := min_le_left sy sy'
    have h₈ := min_le_right sy sy'
    dsimp [ρ]
    split_ands <;> linarith [min_le_left (min r₁ r₂) (min r₃ r₄),
      min_le_right (min r₁ r₂) (min r₃ r₄),
      min_le_left (min sx sx') (min sy sy'), min_le_right (min sx sx') (min sy sy'),
      min_le_left (min (min r₁ r₂) (min r₃ r₄)) (min (min sx sx') (min sy sy')),
      min_le_right (min (min r₁ r₂) (min r₃ r₄)) (min (min sx sx') (min sy sy'))]
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇, h₈⟩ := hsmall
  obtain ⟨hf, hfs, hfz⟩ := normalizedBumpDifference hρ
    ((closedBall_subset_ball h₅).trans hbx) ((closedBall_subset_ball h₆).trans hbx')
  obtain ⟨hg, hgs, hgz⟩ := normalizedBumpDifference hρ
    ((closedBall_subset_ball h₇).trans hby) ((closedBall_subset_ball h₈).trans hby')
  have h := hzero _ _ hf hg hfs hgs hfz hgz
  let I (p q : ℝ) : ℝ := ∫ z : ℝ × ℝ, K z *
    ((normalizedBump p ρ hρ).normed volume z.1 * (normalizedBump q ρ hρ).normed volume z.2)
  have hI (p q : ℝ) : Integrable (fun z : ℝ × ℝ => K z *
      ((normalizedBump p ρ hρ).normed volume z.1 * (normalizedBump q ρ hρ).normed volume z.2)) :=
    mixedBumpIntegrable hK _ _
  have hsum : I x y - I x' y - I x y' + I x' y' = 0 := by
    let term (p q : ℝ) (z : ℝ × ℝ) := K z *
      ((normalizedBump p ρ hρ).normed volume z.1 * (normalizedBump q ρ hρ).normed volume z.2)
    have ht (p q : ℝ) : Integrable (term p q) := hI p q
    have he : (∫ z, ((term x y - term x' y - term x y') + term x' y') z) =
        I x y - I x' y - I x y' + I x' y' := by
      rw [show (∫ z, ((term x y - term x' y - term x y') + term x' y') z) =
          (∫ z, (term x y - term x' y - term x y') z) + ∫ z, term x' y' z from
          integral_add (((ht x y).sub (ht x' y)).sub (ht x y')) (ht x' y')]
      rw [show (∫ z, (term x y - term x' y - term x y') z) =
          (∫ z, (term x y - term x' y) z) - ∫ z, term x y' z from
          integral_sub ((ht x y).sub (ht x' y)) (ht x y')]
      rw [show (∫ z, (term x y - term x' y) z) =
          (∫ z, term x y z) - ∫ z, term x' y z from integral_sub (ht x y) (ht x' y)]
    rw [← he, ← h]
    apply integral_congr_ae
    exact Eventually.of_forall fun z => by simp only [Pi.sub_apply, Pi.add_apply, term]; ring
  have happ (p q : ℝ) (hp : ∀ z, dist z (p,q) < ρ → |K z - K (p,q)| ≤ ε) :
      |I p q - K (p,q)| ≤ ε := by
    obtain ⟨_, rfl, ht⟩ := mixedBumpIntegral hK hρ hp
    exact ht
  have happ₁ := abs_le.mp (happ x y fun _ hz => by simpa [Real.dist_eq] using (hp₁ (hz.trans h₁)).le)
  have happ₂ := abs_le.mp (happ x' y fun _ hz => by simpa [Real.dist_eq] using (hp₂ (hz.trans h₂)).le)
  have happ₃ := abs_le.mp (happ x y' fun _ hz => by simpa [Real.dist_eq] using (hp₃ (hz.trans h₃)).le)
  have happ₄ := abs_le.mp (happ x' y' fun _ hz => by simpa [Real.dist_eq] using (hp₄ (hz.trans h₄)).le)
  have hDle : |D| ≤ 4 * ε := abs_le.mpr ⟨by dsimp [D]; linarith [happ₁.2,happ₂.1,happ₃.1,happ₄.2],
    by dsimp [D]; linarith [happ₁.1,happ₂.2,happ₃.2,happ₄.1]⟩
  dsimp [ε] at hDle
  linarith

/-- The continuous pairing measured by a pair of zero-mass probes. -/
def zeroMassKernelReadout (sample : (ℝ × ℝ → ℝ) × (ℝ → ℝ) × (ℝ → ℝ)) : ℝ :=
  ∫ z : ℝ × ℝ, sample.1 z * (sample.2.1 z.1 * sample.2.2 z.2)

/-- Smooth zero-mass product tests detect all mixed differences of a continuous kernel
on a closed rectangle, including anchor points at its boundary. -/
theorem mixed_difference_eq_zero_of_zero_mass_pairing :
    let observe := zeroMassKernelReadout
    ∀ {a b c d : ℝ} {K : ℝ × ℝ → ℝ},
      a < b → c < d → ContinuousOn K (Icc a b ×ˢ Icc c d) →
      (∀ f g : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
        tsupport f ⊆ Ioo a b → tsupport g ⊆ Ioo c d →
        (∫ x, f x) = 0 → (∫ y, g y) = 0 → observe (K, f, g) = 0) →
      ∀ {x x' y y' : ℝ}, x ∈ Icc a b → x' ∈ Icc a b → y ∈ Icc c d → y' ∈ Icc c d →
        K (x, y) - K (x', y) - K (x, y') + K (x', y') = 0 := by
  dsimp only
  intro a b c d K hab hcd hK hzero x x' y y' hx hx' hy hy'
  let p (z : ℝ × ℝ) : ℝ × ℝ := (projIcc a b hab.le z.1, projIcc c d hcd.le z.2)
  have hp : Continuous p := ((continuous_subtype_val.comp continuous_projIcc).comp continuous_fst).prodMk
    ((continuous_subtype_val.comp continuous_projIcc).comp continuous_snd)
  have hpmem (z : ℝ × ℝ) : p z ∈ Icc a b ×ˢ Icc c d :=
    ⟨(projIcc a b hab.le z.1).property, (projIcc c d hcd.le z.2).property⟩
  let K' := K ∘ p
  have hK' : Continuous K' := hK.comp_continuous hp hpmem
  have heq {z : ℝ × ℝ} (hz : z ∈ Icc a b ×ˢ Icc c d) : K' z = K z := by
    rcases hz with ⟨hz₁, hz₂⟩
    simp [K', p, projIcc_of_mem hab.le hz₁, projIcc_of_mem hcd.le hz₂]
  have hzero' : ∀ f g : ℝ → ℝ, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g →
      tsupport f ⊆ Ioo a b → tsupport g ⊆ Ioo c d →
      (∫ x, f x) = 0 → (∫ y, g y) = 0 →
      (∫ z : ℝ × ℝ, K' z * (f z.1 * g z.2)) = 0 := by
    intro f g hf hg hfs hgs hfz hgz
    rw [← hzero f g hf hg hfs hgs hfz hgz]
    unfold zeroMassKernelReadout
    apply integral_congr_ae
    refine Eventually.of_forall fun z => ?_
    by_cases h : f z.1 * g z.2 = 0
    · simp [h]
    have hfa : z.1 ∈ support f := left_ne_zero_of_mul h
    have hga : z.2 ∈ support g := right_ne_zero_of_mul h
    change K' z * (f z.1 * g z.2) = K z * (f z.1 * g z.2)
    rw [heq ⟨Ioo_subset_Icc_self (hfs (subset_tsupport f hfa)),
      Ioo_subset_Icc_self (hgs (subset_tsupport g hga))⟩]
  have hsep : EqOn (fun z : ℝ × ℝ => K' z - K' (x', z.2)) (fun z => K' (z.1,y') - K' (x',y'))
      (Icc a b ×ˢ Icc c d) := by
    have hfix (a' b' : ℝ) (ha' : a' ∈ Ioo a b) (hb' : b' ∈ Ioo c d) :
        K' (a', b') - K' (x', b') - K' (a', y') + K' (x', y') = 0 := by
      have haxis : EqOn
          (fun z : ℝ × ℝ => K' (a', b') - K' (z.1, b') - K' (a', z.2) + K' z)
          (fun _ => 0) (Ioo a b ×ˢ Ioo c d) := by
        intro z hz
        exact mixedDifferenceInterior hK' hzero' ha' hz.1 hb' hz.2
      have hc : Continuous (fun z : ℝ × ℝ => K' (a', b') - K' (z.1, b') - K' (a', z.2) + K' z) :=
        ((continuous_const.sub (hK'.comp (continuous_fst.prodMk continuous_const))).sub
          (hK'.comp (continuous_const.prodMk continuous_snd))).add hK'
      have he : (x', y') ∈ closure (Ioo a b ×ˢ Ioo c d) := by
        rw [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hcd.ne]
        exact ⟨hx', hy'⟩
      exact haxis.closure hc continuous_const he
    have hmain : EqOn (fun z : ℝ × ℝ => K' z - K' (x', z.2))
        (fun z => K' (z.1,y') - K' (x',y')) (Ioo a b ×ˢ Ioo c d) := by
      intro z hz
      have hh := hfix z.1 z.2 hz.1 hz.2
      dsimp
      linarith
    have hc₁ : Continuous (fun z : ℝ × ℝ => K' z - K' (x', z.2)) :=
      hK'.sub (hK'.comp (continuous_const.prodMk continuous_snd))
    have hc₂ : Continuous (fun z : ℝ × ℝ => K' (z.1, y') - K' (x', y')) :=
      (hK'.comp (continuous_fst.prodMk continuous_const)).sub continuous_const
    have hfinal := hmain.closure hc₁ hc₂
    rwa [closure_prod_eq, closure_Ioo hab.ne, closure_Ioo hcd.ne] at hfinal
  have hh := hsep (show (x,y) ∈ Icc a b ×ˢ Icc c d from ⟨hx,hy⟩)
  dsimp at hh
  rw [heq ⟨hx,hy⟩, heq ⟨hx',hy⟩, heq ⟨hx,hy'⟩, heq ⟨hx',hy'⟩] at hh
  linarith

end ZeroMassConverse

end Omega
