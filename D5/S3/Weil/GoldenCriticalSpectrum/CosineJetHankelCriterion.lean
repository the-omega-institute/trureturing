/- GID: D5/S3/Weil/GoldenCriticalSpectrum/CosineJetHankelCriterion
   generality: I
   mirror-B: D5/B/S3/Weil/GoldenCriticalSpectrum/CosineJetHankelCriterion
   mirror-E: none(waiver:finite-spectral-criterion)
   anchors: []
   utility: none
   digest: Quantitative cosine scale-jet separation and finite Hankel alias removal. -/

import OmegaBuild.Commands
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import D5.S3.Constants.NewtonHankelRealRootCriterion
import D5.S3.Weil.ZeroSum

/-!
# Paired cosine and scale-jet Hankel matrices

For a finite conjugation-stable spectrum, use the actual Weil spectral parameter
and any nonzero real sampling scale. Simultaneous positivity of the cosine and
scale-jet Newton-Hankel matrices is equivalent to critical-line or real-axis
location. Repeated nodes and arbitrary multiplicities are allowed.

The real-axis alternative is essential. No infinite zero sum, smooth-test
realization, or positivity of the complete Weil form is asserted.
-/

compile_only_with_mathlib

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section
namespace D5.S3.Weil.GoldenCriticalSpectrum.CosineJetHankelCriterion

open D5.S3.Weil.ZeroSum D5.S3.Weil.Convention
open D5.S3.Constants.NewtonHankelRealRootCriterion
open scoped ComplexConjugate

namespace CosineScaleJet

/-- The even cosine coordinate. -/
def value (z : ℂ) : ℂ := 2 * Complex.cos z

/-- The first derivative with respect to the dilation parameter at one. -/
def scaleJet (z : ℂ) : ℂ := deriv (fun t : ℂ => value (t * z)) 1

private theorem scaleJet_eq (z : ℂ) :
    scaleJet z = -2 * z * Complex.sin z := by
  have h := (((Complex.hasDerivAt_cos (1 * z)).comp 1
    ((hasDerivAt_id (1 : ℂ)).mul_const z)).const_mul 2).deriv
  change deriv (fun t : ℂ => 2 * Complex.cos (t * z)) 1 = _
  calc
    _ = 2 * (-Complex.sin z * z) := by
      simpa only [Function.comp_def, id_eq, one_mul] using h
    _ = _ := by ring

private theorem value_im (z : ℂ) :
    (value z).im = -2 * Real.sin z.re * Real.sinh z.im := by
  unfold value
  rw [Complex.cos_eq]
  simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_sin,
    ← Complex.ofReal_sinh]; ring

private theorem scaleJet_im (z : ℂ) :
    (scaleJet z).im = -2 * (z.re * Real.cos z.re * Real.sinh z.im +
      z.im * Real.sin z.re * Real.cosh z.im) := by
  rw [scaleJet_eq, Complex.sin_eq]
  simp [Complex.mul_re, Complex.mul_im, ← Complex.ofReal_sin,
    ← Complex.ofReal_cos, ← Complex.ofReal_sinh]; ring

/-- A quantitative lower bound for the joint imaginary-coordinate energy.
The bound retains both the real-axis and imaginary-axis degeneracies. -/
private theorem separation (z : ℂ) :
    4 * z.re ^ 2 * z.im ^ 2 ≤
      (z.re ^ 2 + 1 + Real.cosh z.im ^ 2) *
        ((value z).im ^ 2 + (scaleJet z).im ^ 2) := by
  by_cases hy : z.im = 0
  · simp only [hy, zero_pow (by decide : 2 ≠ 0), mul_zero, Real.cosh_zero]
    positivity
  let x := z.re
  let y := z.im
  let s := Real.sinh y
  let A := (value z).im
  let B := (scaleJet z).im
  let r := y * Real.cosh y / s
  have hsne : s ≠ 0 := Real.sinh_ne_zero.mpr hy
  have hab : |y| ≤ |s| := by
    rw [show |s| = Real.sinh |y| from Real.abs_sinh y]
    exact Real.self_le_sinh_iff.mpr (abs_nonneg y)
  have hs : y ^ 2 ≤ s ^ 2 := by
    nlinarith [sq_abs y, sq_abs s, abs_nonneg y, abs_nonneg s]
  have hrabs : |r| ≤ Real.cosh y := by
    calc
      |r| = (|y| / |s|) * Real.cosh y := by
        dsimp [r]
        rw [abs_div, abs_mul, abs_of_pos (Real.cosh_pos y)]
        ring
      _ ≤ 1 * Real.cosh y :=
        mul_le_mul_of_nonneg_right
          ((div_le_one (abs_pos.mpr hsne)).mpr hab) (Real.cosh_pos y).le
      _ = Real.cosh y := one_mul _
  have hr : r ^ 2 ≤ Real.cosh y ^ 2 := by
    nlinarith [sq_abs r, Real.cosh_pos y, abs_nonneg r]
  have hA : A = -2 * Real.sin x * s := value_im z
  have hB : B = -2 * (x * Real.cos x * s + y * Real.sin x * Real.cosh y) :=
    scaleJet_im z
  have hres : B - r * A = -2 * x * Real.cos x * s := by
    rw [hA, hB]
    dsimp [r]
    field_simp [hsne]
    ring
  have hid : x ^ 2 * A ^ 2 + (B - r * A) ^ 2 = 4 * x ^ 2 * s ^ 2 := by
    rw [hres, hA]
    calc
      _ = 4 * x ^ 2 * s ^ 2 * (Real.sin x ^ 2 + Real.cos x ^ 2) := by ring
      _ = _ := by rw [Real.sin_sq_add_cos_sq]; ring
  have htri : (B - r * A) ^ 2 ≤ (1 + r ^ 2) * (A ^ 2 + B ^ 2) := by
    nlinarith [sq_nonneg (A + r * B)]
  change 4 * x ^ 2 * y ^ 2 ≤
    (x ^ 2 + 1 + Real.cosh y ^ 2) * (A ^ 2 + B ^ 2)
  calc
    4 * x ^ 2 * y ^ 2 ≤ 4 * x ^ 2 * s ^ 2 :=
      mul_le_mul_of_nonneg_left hs (by positivity)
    _ = x ^ 2 * A ^ 2 + (B - r * A) ^ 2 := hid.symm
    _ ≤ x ^ 2 * A ^ 2 + (1 + r ^ 2) * (A ^ 2 + B ^ 2) := by
      linarith only [htri]
    _ ≤ x ^ 2 * A ^ 2 + (1 + Real.cosh y ^ 2) * (A ^ 2 + B ^ 2) := by
      gcongr
    _ ≤ (x ^ 2 + 1 + Real.cosh y ^ 2) * (A ^ 2 + B ^ 2) := by
      nlinarith [mul_nonneg (sq_nonneg x) (sq_nonneg B)]

/-- The value and first scale jet are simultaneously real exactly on the two axes. -/
private theorem real_iff_axes (z : ℂ) :
    ((value z).im = 0 ∧ (scaleJet z).im = 0) ↔ z.re = 0 ∨ z.im = 0 := by
  constructor
  · rintro ⟨hA, hB⟩
    have h := separation z
    rw [hA, hB] at h
    have hz : (z.re * z.im) ^ 2 = 0 := by nlinarith [sq_nonneg (z.re * z.im)]
    exact mul_eq_zero.mp (sq_eq_zero_iff.mp hz)
  · intro h
    rw [value_im, scaleJet_im]
    rcases h with h | h <;> simp [h]

end CosineScaleJet

open CosineScaleJet

/-- Quantitative node separation and a paired finite moment criterion.
For a spectrum without real points the right side is exactly critical-line location. -/
theorem cosine_jet_energy_and_hankel_criterion {d : ℕ}
    (rho : Fin d → ℂ) (t : ℝ) (ht : t ≠ 0)
    (hconj : ∀ w, w ∈ Finset.univ.image rho ↔
      conj w ∈ Finset.univ.image rho) :
    (∀ j,
      4 * (((t : ℂ) * spectralParameter (rho j)).re) ^ 2 *
          (((t : ℂ) * spectralParameter (rho j)).im) ^ 2 ≤
        ((((t : ℂ) * spectralParameter (rho j)).re) ^ 2 + 1 +
            Real.cosh (((t : ℂ) * spectralParameter (rho j)).im) ^ 2) *
          ((value ((t : ℂ) * spectralParameter (rho j))).im ^ 2 +
            (scaleJet ((t : ℂ) * spectralParameter (rho j))).im ^ 2)) ∧
    (((newtonHankel (fun j => value ((t : ℂ) * spectralParameter (rho j)))).PosSemidef ∧
      (newtonHankel (fun j => scaleJet ((t : ℂ) * spectralParameter (rho j)))).PosSemidef) ↔
      ∀ j, (rho j).re = criticalAbscissa ∨ (rho j).im = 0) := by
  refine ⟨fun j => separation ((t : ℂ) * spectralParameter (rho j)), ?_⟩
  classical
  have harg (w : ℂ) : (t : ℂ) * spectralParameter (conj w) =
      -conj ((t : ℂ) * spectralParameter w) := by
    simp [spectralParameter_conjugation]
  have htwo : conj (2 : ℂ) = 2 := Complex.conj_ofReal 2
  have hvalue (w : ℂ) :
      value ((t : ℂ) * spectralParameter (conj w)) =
        conj (value ((t : ℂ) * spectralParameter w)) := by
    rw [harg]
    generalize (t : ℂ) * spectralParameter w = z
    simp only [value, Complex.cos_neg, Complex.cos_conj, map_mul, htwo]
  have hjet (w : ℂ) :
      scaleJet ((t : ℂ) * spectralParameter (conj w)) =
        conj (scaleJet ((t : ℂ) * spectralParameter w)) := by
    rw [harg]
    generalize (t : ℂ) * spectralParameter w = z
    simp only [scaleJet_eq, Complex.sin_neg, Complex.sin_conj, map_mul, map_neg, htwo]
    ring
  have transport (f : ℂ → ℂ) (hf : ∀ w, f (conj w) = conj (f w)) :
      ∀ w, w ∈ Finset.univ.image (fun j => f (rho j)) ↔
        conj w ∈ Finset.univ.image (fun j => f (rho j)) := by
    have step : ∀ w, w ∈ Finset.univ.image (fun j => f (rho j)) →
        conj w ∈ Finset.univ.image (fun j => f (rho j)) := by
      intro w hw
      obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hw
      obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp
        ((hconj (rho j)).mp (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, rfl⟩))
      exact Finset.mem_image.mpr ⟨k, hk, by rw [heq, hf]⟩
    intro w
    exact ⟨step w, fun h => by simpa using step (conj w) h⟩
  rw [newtonHankel_posSemidef_iff_roots_real _
      (transport (fun w => value ((t : ℂ) * spectralParameter w)) hvalue),
    newtonHankel_posSemidef_iff_roots_real _
      (transport (fun w => scaleJet ((t : ℂ) * spectralParameter w)) hjet)]
  constructor
  · rintro ⟨hC, hJ⟩ j
    obtain ⟨a, ha⟩ := hC j
    obtain ⟨b, hb⟩ := hJ j
    have haxes := (real_iff_axes ((t : ℂ) * spectralParameter (rho j))).mp
      ⟨by rw [ha]; rfl, by rw [hb]; rfl⟩
    rcases haxes with hx | hy
    · right
      have h : t * (rho j).im = 0 := by
        simpa [spectralParameter, Complex.mul_re] using hx
      exact (mul_eq_zero.mp h).resolve_left ht
    · left
      have h : t * ((rho j).re - criticalAbscissa) = 0 := by
        simpa [spectralParameter, Complex.mul_im] using congrArg Neg.neg hy
      exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left ht)
  · intro h
    have hreal (j : Fin d) :
        (value ((t : ℂ) * spectralParameter (rho j))).im = 0 ∧
        (scaleJet ((t : ℂ) * spectralParameter (rho j))).im = 0 := by
      apply (real_iff_axes _).mpr
      rcases h j with hj | hj
      · right
        simp [spectralParameter, hj, Complex.mul_im]
      · left
        simp [spectralParameter, hj, Complex.mul_re]
    constructor
    · intro j
      refine ⟨(value ((t : ℂ) * spectralParameter (rho j))).re, ?_⟩
      apply Complex.ext <;> simp [(hreal j).1]
    · intro j
      refine ⟨(scaleJet ((t : ℂ) * spectralParameter (rho j))).re, ?_⟩
      apply Complex.ext <;> simp [(hreal j).2]

#print axioms cosine_jet_energy_and_hankel_criterion

end D5.S3.Weil.GoldenCriticalSpectrum.CosineJetHankelCriterion
