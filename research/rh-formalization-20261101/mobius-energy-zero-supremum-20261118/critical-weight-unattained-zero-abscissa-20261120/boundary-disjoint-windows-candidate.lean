import D5.S3.Weil.ZetaPntBounds.MobiusDyadicBoundary
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
Source draft of the disjoint-window obstruction. Each zero gives a lower bound on
the weighted reciprocal mass on its own ordinate interval. The finite sum uses the
same boundary density as the weighted Möbius energy theorem.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open Complex Filter MeasureTheory Set
open scoped BigOperators

namespace D5.S3.Weil.ZetaPntBounds.MobiusDyadicBoundaryWindows

open D5.S3.Arith.Robin.ForwardKernel.KappaGap (zeroAbscissa zero_re_le_abscissa)
open D5.S3.Weil.Mertens.MobiusDyadicEnergy (mobiusDyadicDifference)
open D5.S3.Weil.ZeroSum (IsNontrivialZero)
open D5.S3.Weil.ZetaPntBounds.MobiusDyadicBoundary
  (weighted_reciprocal_zeta_sq_bound_of_mobiusDyadicEnergy)
open D5.S3.Weil.ZetaPntBounds.MobiusPartialSumL2Divergence (exists_nontrivial_zero_re_ge_half)

private def window (θ : ℝ) (ρ : ℂ) : Set ℝ :=
  Ioo (ρ.im - (θ - ρ.re)) (ρ.im + (θ - ρ.re))

private def rectangle (θ : ℝ) (ρ : ℂ) : Set ℂ :=
  ({z : ℂ | ρ.re ≤ z.re} ∩ {z : ℂ | z.re ≤ θ}) ∩
    ({z : ℂ | ρ.im - (θ - ρ.re) ≤ z.im} ∩ {z : ℂ | z.im ≤ ρ.im + (θ - ρ.re)})

private def reciprocalDensity (θ y : ℝ) : ℝ :=
  1 / ((1 + |y|) ^ 2 * ‖riemannZeta ((θ : ℂ) + (y : ℂ) * I)‖ ^ 2)

private theorem norm_zeta_le_of_zero_window {θ M y : ℝ} {ρ : ℂ}
    (hΘ : θ < 1) (hρ : riemannZeta ρ = 0) (hgap : ρ.re < θ) (hM : 0 ≤ M)
    (hderiv : ∀ z ∈ rectangle θ ρ, ‖deriv riemannZeta z‖ ≤ M)
    (hy : y ∈ window θ ρ) :
    ‖riemannZeta ((θ : ℂ) + (y : ℂ) * I)‖ ≤ 2 * (θ - ρ.re) * M := by
  let z : ℂ := (θ : ℂ) + (y : ℂ) * I
  let δ : ℝ := θ - ρ.re
  have hd : 0 < δ := sub_pos.mpr hgap
  have hzr : z.re = θ := by simp [z, Complex.mul_re]
  have hzi : z.im = y := by simp [z, Complex.mul_im]
  have hconv : Convex ℝ (rectangle θ ρ) :=
    ((convex_halfSpace_re_ge ρ.re).inter (convex_halfSpace_re_le θ)).inter
      ((convex_halfSpace_im_ge _).inter (convex_halfSpace_im_le _))
  have hmemρ : ρ ∈ rectangle θ ρ :=
    ⟨⟨le_rfl, hgap.le⟩, ⟨by change ρ.im - δ ≤ _; linarith,
      by change _ ≤ ρ.im + δ; linarith⟩⟩
  have hmemz : z ∈ rectangle θ ρ := by
    refine ⟨⟨by rw [show z.re = θ from hzr]; exact hgap.le, by exact hzr.le⟩, ?_⟩
    exact ⟨by rw [show z.im = y from hzi]; exact hy.1.le,
      by rw [show z.im = y from hzi]; exact hy.2.le⟩
  have hdiff (w : ℂ) (hw : w ∈ rectangle θ ρ) : DifferentiableAt ℂ riemannZeta w := by
    apply differentiableAt_riemannZeta
    intro he
    have hr : w.re ≤ θ := hw.1.2
    rw [he, Complex.one_re] at hr
    linarith
  have hmv := Convex.norm_image_sub_le_of_norm_deriv_le
    hdiff hderiv hconv hmemρ hmemz
  rw [hρ, sub_zero] at hmv
  have hdist : ‖z - ρ‖ ≤ 2 * δ := by
    refine (Complex.norm_le_abs_re_add_abs_im (z - ρ)).trans ?_
    rw [Complex.sub_re, Complex.sub_im, hzr, hzi, abs_of_pos hd]
    have ha : |y - ρ.im| ≤ δ := abs_le.mpr
      ⟨by change ρ.im - δ < y at hy; linarith, by linarith only [hy.2]⟩
    linarith
  exact hmv.trans (by simpa only [mul_comm M] using mul_le_mul_of_nonneg_left hdist hM)

private theorem window_mass_lower {θ M : ℝ} {ρ : ℂ}
    (hΘ : θ < 1) (hρ : IsNontrivialZero ρ) (hgap : ρ.re < θ) (hM : 0 < M)
    (hzero : ∀ y : ℝ, riemannZeta ((θ : ℂ) + (y : ℂ) * I) ≠ 0)
    (hderiv : ∀ z ∈ rectangle θ ρ, ‖deriv riemannZeta z‖ ≤ M)
    (hInt : Integrable (reciprocalDensity θ)) :
    1 / (8 * (θ - ρ.re) * M ^ 2 * (1 + |ρ.im|) ^ 2) ≤
      ∫ y in window θ ρ, reciprocalDensity θ y := by
  let δ := θ - ρ.re
  let B := (16 : ℝ) * δ ^ 2 * M ^ 2 * (1 + |ρ.im|) ^ 2
  have hd : 0 < δ := sub_pos.mpr hgap
  have hd₁ : δ ≤ 1 := by dsimp [δ]; linarith [hρ.2.1]
  have hB : 0 < B := by dsimp [B]; positivity
  have hpoint (y : ℝ) (hy : y ∈ window θ ρ) :
      1 / B ≤ reciprocalDensity θ y := by
    have hbound := norm_zeta_le_of_zero_window hΘ hρ.1 hgap hM.le hderiv hy
    have hy₀ : |y - ρ.im| ≤ δ := by
      have hleft : ρ.im - δ < y := hy.1
      have hright : y < ρ.im + δ := hy.2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have hyabs : |y| ≤ |ρ.im| + δ := by
      calc
        _ = |ρ.im + (y - ρ.im)| := by ring_nf
        _ ≤ |ρ.im| + |y - ρ.im| := abs_add_le _ _
        _ ≤ _ := add_le_add le_rfl hy₀
    have hyd : 1 + |y| ≤ 2 * (1 + |ρ.im|) := by linarith [abs_nonneg ρ.im]
    have hden : (1 + |y|) ^ 2 * ‖riemannZeta ((θ : ℂ) + (y : ℂ) * I)‖ ^ 2 ≤ B := by
      calc
        _ ≤ (2 * (1 + |ρ.im|)) ^ 2 * (2 * δ * M) ^ 2 := by
          exact mul_le_mul
            (pow_le_pow_left₀ (by positivity) hyd 2)
            (pow_le_pow_left₀ (norm_nonneg _) hbound 2) (by positivity) (by positivity)
        _ = _ := by dsimp [B]; ring
    have hpos : 0 < (1 + |y|) ^ 2 * ‖riemannZeta ((θ : ℂ) + (y : ℂ) * I)‖ ^ 2 :=
      mul_pos (by positivity) (pow_pos (norm_pos_iff.mpr (hzero y)) _)
    exact one_div_le_one_div_of_le hpos hden
  have hfinite : volume (window θ ρ) ≠ ⊤ := by
    exact measure_Ioo_lt_top.ne
  have hconst : IntegrableOn (fun _ : ℝ => 1 / B) (window θ ρ) :=
    integrableOn_const hfinite
  have hm : MeasurableSet (window θ ρ) := measurableSet_Ioo
  calc
    _ = ∫ _ in window θ ρ, 1 / B := by
      rw [integral_const, Measure.real_restrict_apply_univ, smul_eq_mul]
      change _ = volume.real (Ioo (ρ.im - δ) (ρ.im + δ)) * (1 / B)
      rw [Real.volume_real_Ioo_of_le (by linarith)]
      dsimp [B]
      field_simp [hd.ne', hM.ne', show 1 + |ρ.im| ≠ 0 by positivity]
      ring
    _ ≤ _ := setIntegral_mono_on hconst hInt.integrableOn hm hpoint

/-- Critical energy bounds the sum of the reciprocal spikes from a finite family of
zeros with disjoint ordinate windows. M bounds the first derivative on each window's
rectangle; it can be chosen as its compact maximum, or any positive upper bound. -/
theorem finite_gap_mass_le_of_critical_energy {ι : Type} (t : Finset ι)
    (ρ : ι → ℂ) (M : ι → ℝ) (hΘ : zeroAbscissa < 1)
    (hunattained : ∀ z : ℂ, IsNontrivialZero z → z.re ≠ zeroAbscissa)
    (hρ : ∀ i ∈ t, IsNontrivialZero (ρ i)) (hM : ∀ i ∈ t, 0 < M i)
    (hderiv : ∀ i ∈ t, ∀ z ∈ rectangle zeroAbscissa (ρ i), ‖deriv riemannZeta z‖ ≤ M i)
    (hdisjoint : Set.Pairwise (↑t) (Disjoint on fun i => window zeroAbscissa (ρ i)))
    (hE : IntegrableOn
      (fun x : ℝ => mobiusDyadicDifference x ^ 2 * x ^ (-(2 * zeroAbscissa - 1))) (Ioi 1)) :
    (∑ i ∈ t, 1 / (8 * (zeroAbscissa - (ρ i).re) * (M i) ^ 2 * (1 + |(ρ i).im|) ^ 2)) ≤
      4 + 4 * Real.pi *
        (∫ x in Ioi (1 : ℝ), mobiusDyadicDifference x ^ 2 * x ^ (-(2 * zeroAbscissa - 1))) /
        (1 - (2 : ℝ) ^ (zeroAbscissa - 1)) ^ 2 := by
  obtain ⟨r, hr, hh⟩ := exists_nontrivial_zero_re_ge_half
  have hΘhalf := hh.trans (zero_re_le_abscissa hr)
  have hzero (y : ℝ) : riemannZeta ((zeroAbscissa : ℂ) + (y : ℂ) * I) ≠ 0 := by
    let z : ℂ := (zeroAbscissa : ℂ) + (y : ℂ) * I
    have hre : z.re = zeroAbscissa := by simp [z, Complex.mul_re]
    intro hz
    exact hunattained z ⟨hz, by rw [hre]; linarith, by rwa [hre]⟩ hre
  obtain ⟨hInt, hbound⟩ :=
    weighted_reciprocal_zeta_sq_bound_of_mobiusDyadicEnergy
      (by linarith : 0 ≤ zeroAbscissa) (by linarith : zeroAbscissa < 2)
      hΘ.ne hzero hE
  change Integrable (reciprocalDensity zeroAbscissa) at hInt
  let windows : ι → Set ℝ := fun i => window zeroAbscissa (ρ i)
  have hmeas (i : ι) : MeasurableSet (windows i) := measurableSet_Ioo
  have hgap (i : ι) (hi : i ∈ t) : (ρ i).re < zeroAbscissa :=
    lt_of_le_of_ne (zero_re_le_abscissa (hρ i hi)) (hunattained _ (hρ i hi))
  calc
    _ ≤ ∑ i ∈ t, ∫ y in windows i, reciprocalDensity zeroAbscissa y :=
      Finset.sum_le_sum fun i hi => window_mass_lower hΘ (hρ i hi) (hgap i hi)
        (hM i hi) hzero (hderiv i hi) hInt
    _ = ∫ y in ⋃ i ∈ t, windows i, reciprocalDensity zeroAbscissa y :=
      (integral_biUnion_finset t (fun i _ => hmeas i) hdisjoint
        (fun _ _ => hInt.integrableOn)).symm
    _ ≤ ∫ y, reciprocalDensity zeroAbscissa y :=
      setIntegral_le_integral hInt (ae_of_all _ fun _ => by
        unfold reciprocalDensity
        positivity)
    _ ≤ _ := hbound

end D5.S3.Weil.ZetaPntBounds.MobiusDyadicBoundaryWindows
