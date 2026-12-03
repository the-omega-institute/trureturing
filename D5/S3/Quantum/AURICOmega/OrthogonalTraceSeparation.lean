/- GID: D5/S3/Quantum/AURICOmega/OrthogonalTraceSeparation
   generality: G
   mirror-B: D5/B/S3/Quantum/AURICOmega/OrthogonalTraceSeparation
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Positive half-angle factors separate matched orthogonal trace numerators. -/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace D5.S3.Quantum.AURICOmega.OrthogonalTraceSeparation

/-- Common denominator of the three acute half-angle cosine coordinates. -/
def denominator (x y z : ℝ) : ℝ := (1 + x^2) * (1 + y^2) * (1 + z^2)

/-- Numerator of the product of the three leg cosines. -/
def productNumerator (x y z : ℝ) : ℝ := (1 - x^2) * (1 - y^2) * (1 - z^2)

/-- Numerator of the cosine of the total normal angle. -/
def totalAngleNumerator (x y z : ℝ) : ℝ :=
  productNumerator x y z -
    4 * (x * y * (1 - z^2) + x * z * (1 - y^2) + y * z * (1 - x^2))

/-- Numerator of the sum of the three leg cosines. -/
def cosineSumNumerator (x y z : ℝ) : ℝ :=
  (1 - x^2) * (1 + y^2) * (1 + z^2) +
    (1 - y^2) * (1 + x^2) * (1 + z^2) +
    (1 - z^2) * (1 + x^2) * (1 + y^2)

private def pairProductSumNumerator (x y z : ℝ) : ℝ :=
  (1 - x^2) * (1 - y^2) * (1 + z^2) +
    (1 - x^2) * (1 - z^2) * (1 + y^2) +
    (1 - y^2) * (1 - z^2) * (1 + x^2)

/-- Numerator of the closed three-leg tangent trace, over the common
denominator plus the product numerator. -/
def threeLegTraceNumerator (x y z : ℝ) : ℝ :=
  cosineSumNumerator x y z + pairProductSumNumerator x y z

/-- Squared numerator of the sum of the two matching leg cosines. -/
def matchingSquare (x y z : ℝ) : ℝ :=
  (denominator x y z + totalAngleNumerator x y z) *
    (denominator x y z + 2 * productNumerator x y z - totalAngleNumerator x y z)

/-- Positive acute triple legs give both strict gaps for a matching pair. The
variable `u` is the common denominator times the pair's cosine sum. -/
theorem matched_trace_gaps {x y z u : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx₁ : x < 1) (hy₁ : y < 1) (hz₁ : z < 1)
    (hhalf : x*y + x*z + y*z < 1)
    (hu : 0 ≤ u) (hmatch : u^2 = matchingSquare x y z) :
    u < cosineSumNumerator x y z - denominator x y z ∧
      2*u < threeLegTraceNumerator x y z - denominator x y z - productNumerator x y z := by
  let s₁ := x+y+z
  let s₂ := x*y+x*z+y*z
  let s₃ := x*y*z
  have hs₂ : s₂ < 1 := hhalf
  have hs₂₀ : 0 ≤ s₂ := by dsimp [s₂]; positivity
  have hs₃₀ : 0 < s₃ := by dsimp [s₃]; positivity
  have hxy' : x*y < x := by simpa using mul_lt_mul_of_pos_left hy₁ hx
  have hxy : x*y < 1 := hxy'.trans hx₁
  have hs₃₁ : s₃ < s₁ := by
    have h := mul_lt_mul_of_pos_right hxy hz
    dsimp [s₃, s₁]
    linarith only [h, hx, hy]
  have hsum : 0 < 1 - s₂ := sub_pos.mpr hs₂
  have hdiff : 0 < s₁ - s₃ := sub_pos.mpr hs₃₁
  have hlinear : 0 < 2*s₁ - (1+s₂)*s₃ := by
    have h := mul_lt_mul_of_pos_right (show 1+s₂ < 2 by linarith only [hs₂]) hs₃₀
    linarith only [h, hs₃₁]
  have hsum_pos : 0 < cosineSumNumerator x y z - denominator x y z := by
    have hfactor :
        cosineSumNumerator x y z - denominator x y z =
          2 * ((1 - s₂) * (1 + s₂)) + 4 * s₃ * (s₁ - s₃) := by
      unfold cosineSumNumerator denominator
      dsimp [s₁, s₂, s₃]
      ring
    rw [hfactor]
    positivity
  have hpair_pos : 0 < pairProductSumNumerator x y z - productNumerator x y z := by
    have hx₂ : 0 < 1-x^2 := by nlinarith only [mul_pos (sub_pos.mpr hx₁) (show 0 < 1+x by linarith only [hx])]
    have hy₂ : 0 < 1-y^2 := by nlinarith only [mul_pos (sub_pos.mpr hy₁) (show 0 < 1+y by linarith only [hy])]
    have hz₂ : 0 < 1-z^2 := by nlinarith only [mul_pos (sub_pos.mpr hz₁) (show 0 < 1+z by linarith only [hz])]
    calc
      0 < (1-x^2)*(1-y^2)*(2*z^2) + (1-x^2)*(1-z^2)*(1+y^2) +
            (1-y^2)*(1-z^2)*(1+x^2) := by positivity
      _ = pairProductSumNumerator x y z - productNumerator x y z := by
        unfold pairProductSumNumerator productNumerator
        ring
  have htrace_pos : 0 < threeLegTraceNumerator x y z -
      denominator x y z - productNumerator x y z := by
    unfold threeLegTraceNumerator
    linarith only [hsum_pos, hpair_pos]
  have hsmall_factor :
      (cosineSumNumerator x y z - denominator x y z)^2 - matchingSquare x y z =
        16*s₃*(s₃*(s₁-s₃)^2 + (1-s₂)*(2*s₁-(1+s₂)*s₃)) := by
    unfold cosineSumNumerator matchingSquare totalAngleNumerator
      productNumerator denominator
    dsimp [s₁, s₂, s₃]
    ring
  have hlarge_factor :
      (threeLegTraceNumerator x y z - denominator x y z - productNumerator x y z)^2 -
          4*matchingSquare x y z =
        64*s₃*s₁*(2*(1-s₂) + s₃*s₁) := by
    unfold threeLegTraceNumerator cosineSumNumerator pairProductSumNumerator
      matchingSquare totalAngleNumerator productNumerator denominator
    dsimp [s₁, s₂, s₃]
    ring
  have hsmall_pos : 0 < 16*s₃*(s₃*(s₁-s₃)^2 + (1-s₂)*(2*s₁-(1+s₂)*s₃)) := by positivity
  have hs₁₀ : 0 < s₁ := by dsimp [s₁]; positivity
  have hlarge_pos : 0 < 64*s₃*s₁*(2*(1-s₂) + s₃*s₁) := by positivity
  constructor
  · apply (sq_lt_sq₀ hu hsum_pos.le).mp
    nlinarith only [hmatch, hsmall_factor, hsmall_pos]
  · apply (sq_lt_sq₀ (show 0 ≤ 2*u by positivity) htrace_pos.le).mp
    nlinarith only [hmatch, hlarge_factor, hlarge_pos]

/-- The replacement also separates the trace within a longer chain. The ratio
`t` is the total clock product divided by the original triple's product. -/
theorem matched_trace_gap_in_chain {x y z u t : ℝ}
    (hx : 0 < x) (hy : 0 < y) (hz : 0 < z)
    (hx₁ : x < 1) (hy₁ : y < 1) (hz₁ : z < 1)
    (hhalf : x*y + x*z + y*z < 1)
    (hu : 0 ≤ u) (hmatch : u^2 = matchingSquare x y z)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    0 < (1-t)*(cosineSumNumerator x y z - denominator x y z - u) +
      t*(threeLegTraceNumerator x y z - denominator x y z - productNumerator x y z - 2*u) := by
  obtain ⟨ha, hb⟩ := matched_trace_gaps hx hy hz hx₁ hy₁ hz₁ hhalf hu hmatch
  have ha' := sub_pos.mpr ha
  have hb' := sub_pos.mpr hb
  rcases eq_or_lt_of_le ht₀ with ht | ht
  · simpa [← ht] using ha'
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht₁) ha'.le) (mul_pos ht hb')

end D5.S3.Quantum.AURICOmega.OrthogonalTraceSeparation
