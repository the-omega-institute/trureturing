import D5.S3.Weil.Mertens.Cryptids.VonMangoldtCount.Foundation
import D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData
import D5.S3.Weil.ZetaBridge.AlternatingZetaContinuation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic

/-!
# Scale-dependent Gaussian transfer of zero modes

For log scale `u > 0` and `c > 0`, use the centered Gaussian of variance
`2 * c * u`. Its complex moment changes the zero exponent to `ρ + c * ρ^2`.
For a fixed positive `c`, the quadratic penalty in the ordinate gives a
finite leading spectrum over the entire set of nontrivial zeta zeros.
-/

set_option autoImplicit false

open MeasureTheory ProbabilityTheory
open scoped BigOperators NNReal

namespace ScaleGaussianSpectralDraft

noncomputable section

def scaleVariance (c u : ℝ) : ℝ≥0 := Real.toNNReal (2 * c * u)

def scaleGaussian (c u : ℝ) : Measure ℝ := gaussianReal 0 (scaleVariance c u)

def effectiveExponent (c : ℝ) (ρ : ℂ) : ℂ := ρ + (c : ℂ) * ρ ^ 2

private theorem scaleVariance_coe {c u : ℝ} (hc : 0 < c) (hu : 0 < u) :
    (scaleVariance c u : ℝ) = 2 * c * u := by
  unfold scaleVariance
  exact Real.coe_toNNReal _ (by positivity)

private theorem shifted_mode_eq (ρ : ℂ) (u v : ℝ) :
    Complex.exp (ρ * ((u + v : ℝ) : ℂ)) =
      Complex.exp (ρ * (u : ℂ)) * Complex.exp (ρ * (v : ℂ)) := by
  rw [Complex.ofReal_add, mul_add, Complex.exp_add]

theorem integrable_mode (c u : ℝ) (ρ : ℂ) :
    Integrable (fun v : ℝ => Complex.exp (ρ * ((u + v : ℝ) : ℂ))) (scaleGaussian c u) := by
  have hmem : ρ.re ∈ integrableExpSet id (gaussianReal 0 (scaleVariance c u)) := by
    simp only [integrableExpSet_id_gaussianReal, Set.mem_univ]
  have h : Integrable (fun v : ℝ => Complex.exp (ρ * (v : ℂ))) (scaleGaussian c u) := by
    simpa only [id_eq, scaleGaussian] using
      (integrable_cexp_mul_of_re_mem_integrableExpSet (z := ρ) measurable_id.aemeasurable hmem)
  simp_rw [shifted_mode_eq]
  exact h.const_mul _

/-- The logarithmic Gaussian expectation sends each mode to its exact transformed exponent. -/
theorem integral_mode {c u : ℝ} (hc : 0 < c) (hu : 0 < u) (ρ : ℂ) :
    (∫ v : ℝ, Complex.exp (ρ * ((u + v : ℝ) : ℂ)) ∂scaleGaussian c u) =
      Complex.exp (effectiveExponent c ρ * (u : ℂ)) := by
  simp_rw [shifted_mode_eq]
  rw [integral_const_mul]
  change Complex.exp (ρ * (u : ℂ)) * complexMGF id (gaussianReal 0 (scaleVariance c u)) ρ =
    Complex.exp (effectiveExponent c ρ * (u : ℂ))
  rw [complexMGF_id_gaussianReal, ← Complex.exp_add]
  change Complex.exp (ρ * (u : ℂ) +
    (ρ * ((0 : ℝ) : ℂ) + ((scaleVariance c u : ℝ) : ℂ) * ρ ^ 2 / 2)) = _
  rw [scaleVariance_coe hc hu]
  congr 1
  simp only [effectiveExponent, Complex.ofReal_zero, mul_zero, zero_add,
    Complex.ofReal_mul, Complex.ofReal_ofNat]
  ring

/-- The same transfer written with the normalized Gaussian density against Lebesgue measure. -/
theorem integral_mode_density {c u : ℝ} (hc : 0 < c) (hu : 0 < u) (ρ : ℂ) :
    (∫ v : ℝ, (Real.exp (-(v ^ 2) / (4 * c * u)) / Real.sqrt (4 * Real.pi * c * u)) •
        Complex.exp (ρ * ((u + v : ℝ) : ℂ))) =
      Complex.exp (effectiveExponent c ρ * (u : ℂ)) := by
  have hvar : scaleVariance c u ≠ 0 := by
    exact (Real.toNNReal_pos.mpr (by positivity : 0 < 2 * c * u)).ne'
  have hdensity (v : ℝ) : gaussianPDFReal 0 (scaleVariance c u) v =
      Real.exp (-(v ^ 2) / (4 * c * u)) / Real.sqrt (4 * Real.pi * c * u) := by
    simp only [gaussianPDFReal, scaleVariance_coe hc hu, sub_zero]
    rw [show 2 * Real.pi * (2 * c * u) = 4 * Real.pi * c * u by ring,
      show 2 * (2 * c * u) = 4 * c * u by ring]
    exact (mul_comm _ _).trans (div_eq_mul_inv _ _).symm
  have h := integral_mode hc hu ρ
  rw [scaleGaussian, integral_gaussianReal_eq_integral_smul hvar] at h
  simpa only [hdensity] using h

/-- Absolute summability of the coefficients suffices to exchange the Gaussian expectation
with a countable zero series in the critical strip. Each coefficient is retained. -/
theorem integral_mode_series {ι : Type*} [Countable ι] {c u : ℝ}
    (hc : 0 < c) (hu : 0 < u) (ρ a : ι → ℂ)
    (hstrip : ∀ i, 0 ≤ (ρ i).re ∧ (ρ i).re ≤ 1)
    (ha : Summable (fun i => ‖a i‖)) :
    (∫ v : ℝ, ∑' i, a i * Complex.exp (ρ i * ((u + v : ℝ) : ℂ)) ∂scaleGaussian c u) =
      ∑' i, a i * Complex.exp (effectiveExponent c (ρ i) * (u : ℂ)) := by
  let F (i : ι) (v : ℝ) := a i * Complex.exp (ρ i * ((u + v : ℝ) : ℂ))
  have hF (i : ι) : Integrable (F i) (scaleGaussian c u) :=
    (integrable_mode c u (ρ i)).const_mul (a i)
  have hnorm (i : ι) (v : ℝ) :
      ‖F i v‖ = (‖a i‖ * Real.exp ((ρ i).re * u)) * Real.exp ((ρ i).re * v) := by
    simp only [F, norm_mul, Complex.norm_exp, Complex.mul_re, Complex.ofReal_im,
      Complex.ofReal_re, mul_zero, sub_zero, mul_add, Real.exp_add, mul_assoc]
  have hmoment (β : ℝ) :
      (∫ v : ℝ, Real.exp (β * v) ∂scaleGaussian c u) = Real.exp (c * u * β ^ 2) := by
    change mgf id (gaussianReal 0 (scaleVariance c u)) β = _
    rw [mgf_id_gaussianReal]
    simp only [zero_mul, zero_add, scaleVariance_coe hc hu]
    congr 1
    ring
  have hbound (i : ι) : (∫ v : ℝ, ‖F i v‖ ∂scaleGaussian c u) ≤
      ‖a i‖ * Real.exp (u + c * u) := by
    let β := (ρ i).re
    have hb : 0 ≤ β ∧ β ≤ 1 := hstrip i
    have hb2 : β ^ 2 ≤ 1 := by
      simpa only [one_pow] using (sq_le_sq₀ hb.1 (zero_le_one : (0 : ℝ) ≤ 1)).2 hb.2
    have hlinear : β * u ≤ u := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hb.2 hu.le
    have hquad : c * u * β ^ 2 ≤ c * u := by
      simpa only [mul_one] using
        mul_le_mul_of_nonneg_left hb2 (mul_nonneg hc.le hu.le)
    calc
      (∫ v : ℝ, ‖F i v‖ ∂scaleGaussian c u) =
          (‖a i‖ * Real.exp (β * u)) * Real.exp (c * u * β ^ 2) := by
        simp_rw [hnorm]
        rw [integral_const_mul, hmoment]
      _ = ‖a i‖ * Real.exp (β * u + c * u * β ^ 2) := by
        rw [mul_assoc, ← Real.exp_add]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (add_le_add hlinear hquad))
        (norm_nonneg _)
  have hsum : Summable (fun i => ∫ v : ℝ, ‖F i v‖ ∂scaleGaussian c u) :=
    (ha.mul_right (Real.exp (u + c * u))).of_nonneg_of_le
      (fun _ => integral_nonneg (fun _ => norm_nonneg _)) hbound
  have hexchange := integral_tsum_of_summable_integral_norm hF hsum
  change (∫ v : ℝ, ∑' i, F i v ∂scaleGaussian c u) = _
  rw [← hexchange]
  apply tsum_congr
  intro i
  dsimp only [F]
  rw [integral_const_mul, integral_mode hc hu]

theorem effectiveExponent_re (c : ℝ) (ρ : ℂ) :
    (effectiveExponent c ρ).re = ρ.re + c * ρ.re ^ 2 - c * ρ.im ^ 2 := by
  simp only [effectiveExponent, pow_two, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem effectiveExponent_im (c : ℝ) (ρ : ℂ) :
    (effectiveExponent c ρ).im = ρ.im * (1 + 2 * c * ρ.re) := by
  simp only [effectiveExponent, pow_two, Complex.add_im, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, zero_add]
  ring

/-- Factor the difference to show that the map preserves distinct zeros in the right half-plane. -/
theorem effectiveExponent_injOn {c : ℝ} (hc : 0 ≤ c) :
    Set.InjOn (effectiveExponent c) {ρ : ℂ | 0 < ρ.re} := by
  intro z hz w hw h
  have hzre : 0 < z.re := hz
  have hwre : 0 < w.re := hw
  have hfactor : (z - w) * (1 + (c : ℂ) * (z + w)) = 0 := by
    calc
      _ = effectiveExponent c z - effectiveExponent c w := by
        unfold effectiveExponent
        ring
      _ = 0 := sub_eq_zero.mpr h
  have hnonzero : 1 + (c : ℂ) * (z + w) ≠ 0 := by
    intro heq
    have hre : 1 + c * (z.re + w.re) = 0 := by
      simpa only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, Complex.zero_re] using congrArg Complex.re heq
    exact (by positivity : 0 < 1 + c * (z.re + w.re)).ne' hre
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfactor).resolve_right hnonzero)

open ConjectureMachines.Semantics.Riemann.VonMangoldtCount
  (IsNontrivialZetaZero mem_criticalStrip_of_isNontrivialZetaZero
    nontrivialZetaZerosUpTo mem_nontrivialZetaZerosUpTo)
open D5.S3.Weil.ZeroData.UnconditionalCanonicalZeroData (zetaZeroData zetaZeroData_isNontrivial)
open D5.S3.Weil.ZetaBridge.AlternatingZetaContinuation (riemannZeta_ne_zero_of_real_mem_Ioo)

/-- A finite nonempty set consists of exactly the maximizers among all nontrivial zeta zeros.
Its transformed ordinates are nonzero and distinguish the maximizing zeros. -/
theorem exists_finite_leading_zeta_spectrum {c : ℝ} (hc : 0 < c) :
    ∃ (A : ℝ) (s : Finset ℂ), s.Nonempty ∧
      (∀ ρ, IsNontrivialZetaZero ρ → (effectiveExponent c ρ).re ≤ A) ∧
      (∀ ρ, ρ ∈ s ↔ IsNontrivialZetaZero ρ ∧ (effectiveExponent c ρ).re = A) ∧
      (∀ ρ ∈ s, (effectiveExponent c ρ).im ≠ 0) ∧
      Set.InjOn (fun ρ => (effectiveExponent c ρ).im) (s : Set ℂ) := by
  classical
  let ρ₀ := zetaZeroData.zero 0
  have h₀ : IsNontrivialZetaZero ρ₀ := by
    have h := zetaZeroData_isNontrivial 0
    have hpos : 0 < ρ₀.re := h.2.1
    have hz : riemannZeta ρ₀ = 0 := h.1
    refine ⟨hz, ?_, ?_⟩
    · rintro ⟨n, hn⟩
      have hre : ρ₀.re = -2 * ((n : ℝ) + 1) := by simpa using congrArg Complex.re hn
      have hn0 : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    · intro heq
      apply riemannZeta_one_ne_zero
      rw [← heq]
      exact hz
  let a := (effectiveExponent c ρ₀).re
  let T := Real.sqrt ((1 + c - a) / c)
  let window := nontrivialZetaZerosUpTo T
  have hcut (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ) (ha : a ≤ (effectiveExponent c ρ).re) :
      ρ ∈ window := by
    obtain ⟨hpos, hlt⟩ := mem_criticalStrip_of_isNontrivialZetaZero hρ
    have hsq : ρ.re ^ 2 ≤ 1 := by
      simpa only [one_pow] using (sq_le_sq₀ hpos.le (zero_le_one : (0 : ℝ) ≤ 1)).2 hlt.le
    have hquad : c * ρ.re ^ 2 ≤ c := by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left hsq hc.le
    rw [effectiveExponent_re] at ha
    have himsq : ρ.im ^ 2 ≤ (1 + c - a) / c := by
      apply (le_div_iff₀' hc).2
      linarith only [hlt.le, hquad, ha]
    have habs : |ρ.im| ^ 2 ≤ (1 + c - a) / c := by
      simpa only [sq_abs] using himsq
    apply mem_nontrivialZetaZerosUpTo.mpr
    exact ⟨hρ, Real.le_sqrt_of_sq_le habs⟩
  have hmem₀ : ρ₀ ∈ window := hcut ρ₀ h₀ le_rfl
  obtain ⟨ρmax, hm, hmax⟩ :=
    window.exists_max_image (fun ρ => (effectiveExponent c ρ).re) ⟨ρ₀, hmem₀⟩
  let A := (effectiveExponent c ρmax).re
  let s := window.filter (fun ρ => (effectiveExponent c ρ).re = A)
  have haA : a ≤ A := hmax ρ₀ hmem₀
  have hglobal (ρ : ℂ) (hρ : IsNontrivialZetaZero ρ) : (effectiveExponent c ρ).re ≤ A := by
    by_cases ha : a ≤ (effectiveExponent c ρ).re
    · exact hmax ρ (hcut ρ hρ ha)
    · exact (lt_of_not_ge ha).le.trans haA
  have hleading (ρ : ℂ) : ρ ∈ s ↔ IsNontrivialZetaZero ρ ∧ (effectiveExponent c ρ).re = A := by
    simp only [s, Finset.mem_filter]
    exact ⟨fun ⟨hρ, heq⟩ => ⟨(mem_nontrivialZetaZerosUpTo.mp hρ).1, heq⟩,
      fun ⟨hρ, heq⟩ => ⟨hcut ρ hρ (by simpa only [heq] using haA), heq⟩⟩
  refine ⟨A, s, ⟨ρmax, Finset.mem_filter.mpr ⟨hm, rfl⟩⟩, hglobal, hleading, ?_, ?_⟩
  · intro ρ hρ
    have hz := ((hleading ρ).mp hρ).1
    obtain ⟨hpos, hlt⟩ := mem_criticalStrip_of_isNontrivialZetaZero hz
    have him : ρ.im ≠ 0 := by
      intro hzero
      have hre : ρ = (ρ.re : ℂ) := by
        apply Complex.ext
        · simp
        · simpa only [Complex.ofReal_im] using hzero
      apply riemannZeta_ne_zero_of_real_mem_Ioo ρ.re hpos hlt
      rw [← hre]
      exact hz.1
    rw [effectiveExponent_im]
    exact mul_ne_zero him (by positivity)
  · intro z hz w hw him
    obtain ⟨hζz, hzre⟩ := (hleading z).mp hz
    obtain ⟨hζw, hwre⟩ := (hleading w).mp hw
    exact effectiveExponent_injOn hc.le (mem_criticalStrip_of_isNontrivialZetaZero hζz).1
      (mem_criticalStrip_of_isNontrivialZetaZero hζw).1 (Complex.ext (hzre.trans hwre.symm) him)

end

end ScaleGaussianSpectralDraft
