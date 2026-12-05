/- GID: D5/S3/Analytic/MomentMinors/FiveBandSharpSymbol
   generality: I
   mirror-B: D5/B/S3/Analytic/MomentMinors/FiveBandSharpSymbol
   mirror-E: none(waiver:five-band-sharp-symbol)
   anchors: []
   utility: none
   digest: An attained sharp five-band symbol floor from three-probe positivity. -/
import D5.S3.Analytic.MomentMinors.FiveBandTriplePositivity

/-! # The sharp five-band symbol floor at three probes -/

namespace D5.S3.Analytic.MomentMinors.FiveBandSharpSymbol

open MeasureTheory
open scoped ComplexConjugate ComplexOrder
open MultibandProbePositivity FiveBandTriplePositivity
open ThreeBandProbePositivity (normalization)

noncomputable section

private theorem real_parts_feasible (x y : ℂ)
    (h : ‖y - x ^ 2‖ ≤ 1 - ‖x‖ ^ 2) :
    2 * x.re ^ 2 - 1 ≤ y.re := by
  have hRe := (abs_le.mp (Complex.abs_re_le_norm (y - x ^ 2))).1
  rw [Complex.sub_re] at hRe
  have hsq := Complex.sq_norm_sub_sq_re x
  have hx : (x ^ 2).re = x.re ^ 2 - x.im ^ 2 := by
    rw [pow_two, Complex.mul_re]
    ring
  linarith

private theorem sharp_floor_real (x y r s : ℝ)
    (hr : 0 ≤ r) (hrs : r ^ 2 = 1 / 2)
    (hs : 0 ≤ s) (hss : s ^ 2 = (1 - r) / 2)
    (hxy : 2 * x ^ 2 - 1 ≤ y) (hy : -r ≤ y) :
    1 - 2 * (r + s) ≤ 1 + 2 * (x + y) := by
  have hrle : r ≤ 7 / 8 := by nlinarith
  have hsquarter : 1 / 4 ≤ s := by nlinarith
  by_cases hx : -s ≤ x
  · linarith
  · have ha : 0 ≤ -x - s := by linarith
    have hb : 0 ≤ 2 * (-x + s) - 1 := by linarith
    have hab := mul_nonneg ha hb
    nlinarith

private def attainingCoefficients (r s : ℝ) (j : ℤ) : ℂ :=
  if j = 0 then 1 else if |j| = 1 then (-s : ℝ)
    else if |j| = 2 then (-r : ℝ) else 0

/-- Over all admissible normalized five-band kernels and unit phases, the symbol has an
attained least value. The attaining kernel uses the same generator and band period. -/
theorem sharp_symbol_floor {u : ℝ → ℂ} (hu : MemLp u 2 volume)
    (hU : 0 < normalization u) {L w b : ℝ} (hL : 0 < L) (hw : w < L)
    (hsupp : ∀ᵐ x : ℝ, x ∉ Set.Icc b (b + w) → u x = 0) :
    let r := Real.sqrt (1 / 2)
    let s := Real.sqrt ((1 - r) / 2)
    let admissible (a : ℤ → ℂ) :=
      a 0 = 1 ∧ (∀ j, 2 < |j| → a j = 0) ∧ (∀ j, a (-j) = conj (a j)) ∧
      (∀ t : Fin 3 → ℝ, (gram u L 2 a t).PosSemidef)
    (∃ a, admissible a ∧ a 1 = ((-s : ℝ) : ℂ) ∧ a 2 = ((-r : ℝ) : ℂ) ∧
      1 + 2 * (a 1 + a 2).re = 1 - 2 * (r + s)) ∧
    (∀ a z, admissible a → ‖z‖ = 1 →
      1 - 2 * (r + s) ≤ 1 + 2 * (a 1 * z + a 2 * z ^ 2).re) := by
  dsimp only
  let r := Real.sqrt (1 / 2)
  let s := Real.sqrt ((1 - r) / 2)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hrs : r ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hrle : r ≤ 1 := by nlinarith
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  have hss : s ^ 2 = (1 - r) / 2 := Real.sq_sqrt (by linarith)
  refine ⟨?_, ?_⟩
  · let a := attainingCoefficients r s
    have h0 : a 0 = 1 := by simp [a, attainingCoefficients]
    have h1 : a 1 = ((-s : ℝ) : ℂ) := by norm_num [a, attainingCoefficients]
    have h2 : a 2 = ((-r : ℝ) : ℂ) := by norm_num [a, attainingCoefficients]
    have hb : ∀ j, 2 < |j| → a j = 0 := by
      intro j hj
      have hzero : j ≠ 0 := by
        intro h
        simp [h] at hj
      have hone : |j| ≠ 1 := by omega
      have htwo : |j| ≠ 2 := by omega
      simp [a, attainingCoefficients, hzero, hone, htwo]
    have hc : ∀ j, a (-j) = conj (a j) := by
      intro j
      simp only [a, attainingCoefficients, abs_neg, neg_eq_zero]
      split_ifs <;> simp
    refine ⟨a, ⟨h0, hb, hc, ?_⟩, h1, h2, ?_⟩
    · apply (three_probes_posSemidef_iff hu hU hL hw hsupp a h0 hb hc).2
      rw [h1, h2, ← Complex.ofReal_pow, ← Complex.ofReal_sub]
      simp only [Complex.norm_real, Real.norm_eq_abs, abs_neg, abs_of_nonneg hr,
        abs_of_nonneg hs, sq_abs]
      rw [abs_of_nonpos (by nlinarith [sq_nonneg (-s)] : -r - (-s) ^ 2 ≤ 0)]
      exact ⟨by nlinarith, by nlinarith, by nlinarith⟩
    · simp only [h1, h2, Complex.add_re, Complex.ofReal_re]
      ring
  · rintro a z ⟨h0, hb, hc, hPSD⟩ hz
    obtain ⟨hconsecutive, hdoubled, _⟩ :=
      (three_probes_posSemidef_iff hu hU hL hw hsupp a h0 hb hc).1 hPSD
    let x := a 1 * z
    let y := a 2 * z ^ 2
    have hx : ‖x‖ = ‖a 1‖ := by simp [x, hz]
    have hy : ‖y‖ = ‖a 2‖ := by simp [y, norm_pow, hz]
    have hphase : y - x ^ 2 = (a 2 - (a 1) ^ 2) * z ^ 2 := by
      dsimp [x, y]
      ring
    have hxy : ‖y - x ^ 2‖ ≤ 1 - ‖x‖ ^ 2 := by
      simpa only [hphase, norm_mul, norm_pow, hz, one_pow, mul_one, hx] using
        hconsecutive
    have hy_bound : ‖y‖ ≤ r := (sq_le_sq₀ (norm_nonneg _) hr).mp (by rw [hy]; nlinarith)
    have hy_real : -r ≤ y.re :=
      (neg_le_neg hy_bound).trans (abs_le.mp (Complex.abs_re_le_norm y)).1
    change 1 - 2 * (r + s) ≤ 1 + 2 * (x + y).re
    rw [Complex.add_re]
    exact sharp_floor_real x.re y.re r s hr hrs hs hss (real_parts_feasible x y hxy) hy_real

end

end D5.S3.Analytic.MomentMinors.FiveBandSharpSymbol
